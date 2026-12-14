import ABCHeight.Interpolation.Homogeneous
import ABCHeight.Interpolation.Interpolation

/-!
# Degree bounds in the independent homogenizing variable B
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

def bAxis (i : ℕ) : Option ℕ → BPoly K
  | none => X none
  | some j => if j = i then X none + X (some i) else X (some j)

lemma bAxis_homogeneous (i : ℕ) (j : Option ℕ) :
    IsWeightedHomogeneous (bWeights fun _ => 1) (bAxis (K:=K) i j) (bWeights (fun _ => 1) j) := by
  cases j with
  | none => exact isWeightedHomogeneous_X _ _ none
  | some j =>
    rw [bAxis]
    split
    · exact (isWeightedHomogeneous_X K _ none).add (isWeightedHomogeneous_X K _ (some i))
    · exact isWeightedHomogeneous_X _ _ (some j)

lemma bAxis_atOne (P : BPoly K) (i : ℕ) :
    atOne (aeval (bAxis (K:=K) i) P) = aeval (shiftOne i) (atOne P) := by
  refine atOne_eval _ _ _ (by simp [atOne, bAxis]) ?_
  intro j
  by_cases h : j = i <;> simp [h, atOne, shiftOne, bAxis]

lemma axis_measure' (d : Exp) (i : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Finsupp.weight (axisWeights i r) d = ordinary d + (r-1)*d i := by
  have he : Finsupp.weight (axisWeights i r) (d.erase i) = ordinary (d.erase i) := by
    rw [ordinary, Finsupp.weight_apply, Finsupp.weight_apply]
    refine sum_congr rfl fun x hx => ?_
    rw [Finsupp.support_erase] at hx
    simp [axisWeights, (mem_erase.mp hx).1]
  have hs : ordinary (Finsupp.single i (d i)) = d i := by
    simp [ordinary, Finsupp.weight_single]
  have ht : d i • axisWeights i r i = d i + (r-1)*d i := by
    rw [axisWeights, ite_eq_left rfl, smul_eq_mul, Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
    have := Nat.le_mul_of_pos_left (d i) hr
    omega
  calc
    _ = Finsupp.weight (axisWeights i r) (d.erase i + Finsupp.single i (d i)) := by
      rw [Finsupp.erase_add_single]
    _ = ordinary (d.erase i + Finsupp.single i (d i)) + (r-1)*d i := by
      rw [map_add, map_add, he, hs, Finsupp.weight_single, ht, add_assoc]
    _ = _ := by rw [Finsupp.erase_add_single]

/-- Homogeneous diagonal estimate over any commutative ring.
The cap at Taylor order j is D_i + (r-1)j. -/
theorem diagonal_degree (S : BPoly K) {q a r D₀ : ℕ} (D : ℕ → ℕ)
    (hr : 1 ≤ r) (hn : S ≠ 0) (hs : bUses q S)
    (hh : IsWeightedHomogeneous (bWeights fun _ => 1) S a)
    (hb : degreeOf none S ≤ D₀)
    (had : ∀ i < q, ∀ d ∈ (aeval (bAxis (K:=K) i) S).support,
      d none ≤ D i + (r-1) * d (some i)) :
    a ≤ r*D₀ + ∑ i ∈ range q, D i := by
  refine diagonal_polynomial (atOne S) D hr (atOne_ne hn hh) (atOne_uses hs)
    (fun _ hd => (atOne_band hh hb hd).1) (fun _ hd => (atOne_band hh hb hd).2) ?_
  intro i hi e he
  rw [← bAxis_atOne] at he
  obtain ⟨d,hd,rfl⟩ := atOne_support he
  have h := homogeneous_eval hh _ (bAxis_homogeneous i) (mem_support_iff.mp hd)
  rw [bWeights_apply] at h
  rw [axis_measure' _ _ hr, Finsupp.some_apply, ← h]
  exact (Nat.add_le_add_right (had i hi d hd) _).trans (by unfold ordinary; omega)

def bMark (c : K) : Option ℕ → BPoly K
  | none => X none
  | some i => X (some i) + C c * X none ^ (i+1)

def bWeight := bWeights fun i => i + 1

lemma bMark_homogeneous (c : K) (j : Option ℕ) :
    IsWeightedHomogeneous bWeight (bMark c j) (bWeight j) := by
  cases j with
  | none => exact isWeightedHomogeneous_X _ _ none
  | some j =>
    apply (isWeightedHomogeneous_X K bWeight (some j)).add
    simpa [bWeight, bWeights] using
      ((isWeightedHomogeneous_X K bWeight none).pow (j+1)).C_mul c

lemma bMark_atOne (P : BPoly K) (c : K) :
    atOne (aeval (bMark c) P) = aeval (markShift c) (atOne P) := by
  exact atOne_eval _ _ _ (by simp [atOne, bMark]) (by simp [atOne, markShift, bMark])

theorem mark_band (P : BPoly K) {L D : ℕ} (c : K)
    (hh : IsWeightedHomogeneous bWeight P L)
    (hb : degreeOf none (aeval (bMark c) P) ≤ D)
    {e : Exp} (he : e ∈ (aeval (markShift c) (atOne P)).support) :
    L ≤ weight e + D := by
  rw [← bMark_atOne] at he
  exact (atOne_band (homogeneous_eval hh _ (bMark_homogeneous c)) hb he).2

/-- Homogeneous marked-sums estimate with individual degree costs. -/
theorem several_degrees (P : BPoly K) {r q L D₀ : ℕ} (c : ℕ → K) (D : ℕ → ℕ)
    (hr : 1 ≤ r) (hs : bUses r P) (hh : IsWeightedHomogeneous bWeight P L)
    (hb : degreeOf none P ≤ D₀)
    (ht : ∀ i < q, degreeOf none (aeval (bMark (c i)) P) ≤ D i)
    (hw : aeval (powSums q c) (atOne P) ≠ 0) :
    L ≤ r*D₀ + ∑ i ∈ range q, D i :=
  several_shifts (atOne P) D c hr (atOne_uses hs)
    (fun _ hd => (atOne_band hh hb hd).1)
    (fun _ hd => (atOne_band hh hb hd).2)
    (fun i hi _ hd => mark_band P _ hh (ht i hi) hd) hw

/-- Full-rank additive interpolation over a ring admitting the
specified independent family of power sums. -/
theorem additive_degree (P : BPoly K) {r L D₀ D₁ : ℕ} (c : ℕ → K)
    (hr : 1 ≤ r) (hn : P ≠ 0) (hs : bUses r P)
    (hh : IsWeightedHomogeneous bWeight P L) (hb : degreeOf none P ≤ D₀)
    (ht : ∀ i < r, degreeOf none (aeval (bMark (c i)) P) ≤ D₁)
    (hind : Separates r r c) :
    L ≤ r*(D₀ + D₁) :=
  additive_interpolation _ c hr (atOne_ne hn hh) (atOne_uses hs)
    (fun _ hd => (atOne_band hh hb hd).1)
    (fun _ hd => (atOne_band hh hb hd).2)
    (fun i hi _ hd => mark_band P _ hh (ht i hi) hd) hind

end ABCHeight.Interpolation
