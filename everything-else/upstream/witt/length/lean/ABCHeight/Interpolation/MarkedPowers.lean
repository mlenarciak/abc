import ABCHeight.Interpolation.Envelope

/-!
# Power sums with prescribed marks and diagonal remainders

A mark c_j contributes c_j z_j^(i+1) to slot i. At z_j=1+t
the remaining polynomial after subtracting c_j has diagonal
weight at least i+1, counting t with weight r.
-/

noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

def powSums (q : ℕ) (c : ℕ → K) (i : ℕ) : MP K :=
  ∑ j ∈ range q, C (c j) * X j ^ (i+1)

def markShift (c : K) (i : ℕ) : MP K := X i + C c

def remainder (q : ℕ) (c : ℕ → K) (j i : ℕ) : MP K :=
  ∑ a ∈ range q, C (c a) *
    if a = j then (1 + X j) ^ (i+1) - 1 else X a ^ (i+1)

theorem powers_envelope (q : ℕ) (c : ℕ → K) (i : ℕ) :
    Envelope q (fun _ => 1) (i+1) (i+1) (powSums q c i) := by
  refine Envelope.sum _ _ fun j hj => ?_
  have h := (Envelope.var (K:=K) q (fun _ => 1) (mem_range.mp hj)).pow (i+1)
  simpa only [zero_add, mul_one] using (Envelope.constant q (fun _ => 1) (c j)).mul h

theorem mark_uses {r : ℕ} (P : MP K) (hs : Uses r P) (c : K) :
    Uses r (aeval (markShift c) P) := by
  have h (i : ℕ) (hi : i < r) : Envelope r (fun _ => 0) 0 0 (markShift c i) :=
    (Envelope.var r (fun _ => 0) hi).add (Envelope.constant _ _ _)
  exact fun _ hd =>
    (Envelope.eval_witness P hs (markShift c) (fun _ => 0) (fun _ => 0) h hd).1

private theorem bump_bounds {q j : ℕ} (hj : j < q) (r i : ℕ) :
    Envelope q (axisWeights j r) r ((i+1)*r) ((1 + X j : MP K) ^ (i+1) - 1) := by
  have hx : Envelope q (axisWeights j r) r r (X j : MP K) := by
    simpa [axisWeights] using
      Envelope.var (K:=K) q (axisWeights j r) hj
  induction i with
  | zero =>
    simpa using hx
  | succ i ih =>
    rw [show (1 + X j : MP K) ^ (i.succ + 1) - 1 =
        ((1 + X j) ^ (i+1) - 1) * (1+X j) + X j by rw [pow_succ]; ring]
    have h1 := (Envelope.one (K:=K) q (axisWeights j r)).weaken le_rfl (Nat.zero_le r)
    have h2 := hx.weaken (Nat.zero_le r) le_rfl
    have h3 := ih.mul (h1.add h2)
    rw [add_zero, ← Nat.succ_mul] at h3
    exact h3.add (hx.weaken le_rfl (by rw [Nat.succ_mul]; omega))

theorem remainder_bounds {q j r : ℕ} (hj : j < q) (c : ℕ → K) (i : ℕ) (hi : i < r) :
    Envelope q (axisWeights j r) (i+1) ((i+1)*r) (remainder q c j i) := by
  refine Envelope.sum _ _ fun a ha => ?_
  have h : Envelope q (axisWeights j r) (i+1) ((i+1)*r)
      (if a = j then (1 + X j : MP K)^(i+1) - 1 else X a^(i+1)) := by
    split
    · exact (bump_bounds hj r i).weaken hi le_rfl
    · rename_i hne
      have v := (Envelope.var (K:=K) q (axisWeights j r) (mem_range.mp ha)).pow (i+1)
      rw [show axisWeights j r a = 1 from ite_eq_right hne, mul_one] at v
      exact v.weaken le_rfl (Nat.le_mul_of_pos_right _ (by omega))
  simpa only [zero_add] using (Envelope.constant q (axisWeights j r) (c a)).mul h

lemma axis_on_powers {q j : ℕ} (hj : j < q) (c : ℕ → K) (i : ℕ) :
    aeval (shiftOne (K:=K) j) (powSums q c i) = remainder q c j i + C (c j) := by
  have hsingle : (∑ a ∈ range q, if a = j then (C (c j) : MP K) else 0) = C (c j) := by
    simp [hj]
  unfold powSums remainder
  rw [map_sum, ← hsingle, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, map_pow, aeval_C, aeval_X]
  change C (c a) * (shiftOne j a : MP K) ^ (i+1) = _
  unfold shiftOne
  split
  · subst a; ring
  · rw [add_zero]

theorem powers_composition {q j : ℕ} (hj : j < q) (c : ℕ → K) (P : MP K) :
    aeval (shiftOne (K:=K) j) (aeval (powSums q c) P) =
      aeval (remainder q c j) (aeval (markShift (c j)) P) := by
  have h : (aeval (shiftOne (K:=K) j)).comp (aeval (powSums q c)) =
      (aeval (remainder q c j)).comp (aeval (markShift (c j))) := by
    ext i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, aeval_X,
      axis_on_powers hj, markShift, map_add, aeval_X, aeval_C]
    rfl
  exact DFunLike.congr_fun h P

end ABCHeight.Interpolation
