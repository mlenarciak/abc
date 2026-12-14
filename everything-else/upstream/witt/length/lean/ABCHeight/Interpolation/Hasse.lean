import ABCHeight.Interpolation.DegreeBounds

/-!
# Hasse coefficients with disjoint support

In a Taylor expansion, a nonzero coefficient at X^d Y^b requires
the original coefficient of X^(d+b) to be nonzero. The two coefficients
are equal if d and b use disjoint variables.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

def taylor : MP K →ₐ[K] MP (MP K) :=
  aeval fun i => C (X i : MP K) + X i

def hasse (b : Exp) (P : MP K) : MP K := (taylor P).coeff b

lemma hasse_C (b : Exp) (a : K) :
    hasse b (C a) = if 0 = b then C a else 0 := by
  rw [hasse, taylor, aeval_C]
  exact coeff_C _ _

lemma hasse_add (b : Exp) (P Q : MP K) :
    hasse b (P + Q) = hasse b P + hasse b Q := by
  rw [hasse, map_add]
  rfl

lemma hasse_mul_X (b : Exp) (P : MP K) (i : ℕ) :
    hasse b (P*X i) = hasse b P * X i +
      if i ∈ b.support then hasse (b-Finsupp.single i 1) P else 0 := by
  unfold hasse taylor
  rw [map_mul, aeval_X, mul_add, mul_comm _ (C _), AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_C_mul, coeff_mul_X', mul_comm (X i)]

lemma hasse_mark (b : Exp) (P : MP K) (c : K) :
    hasse b (aeval (markShift c) P) = aeval (markShift c) (hasse b P) := by
  let f : MP K →ₐ[K] MP K := aeval (markShift c)
  have he : (taylor (K:=K)).comp f = (mapAlgHom (σ:=ℕ) f).comp taylor := by
    refine algHom_ext fun i => ?_
    change taylor (aeval (markShift c) (X i)) = MvPolynomial.map f.toRingHom (taylor (X i))
    rw [aeval_X, markShift, taylor, map_add, aeval_C, aeval_X, map_add,
      map_C, map_X]
    change C (X i) + X i + C (C c) = C (aeval (markShift c) (X i)) + X i
    rw [aeval_X, markShift, map_add, add_right_comm]
  unfold hasse
  change ((taylor.comp f) P).coeff b = f ((taylor P).coeff b)
  rw [he]
  exact coeff_map f.toRingHom _ _

lemma one_at {i : ℕ} {e : Exp} (h : i ∈ e.support) : Finsupp.single i 1 ≤ e :=
  Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))

private lemma support_sum_iff {d b : Exp} {i : ℕ} :
    i ∈ (d+b).support ↔ i ∈ d.support ∨ i ∈ b.support := by
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
  omega

lemma hasse_disjoint {d b : Exp} (h : Disjoint d.support b.support) (P : MP K) :
    (hasse b P).coeff d = P.coeff (d+b) := by
  induction P using MvPolynomial.induction_on generalizing d b with
  | C a =>
    rw [hasse_C, coeff_C]
    by_cases h0 : 0 = b
    · subst b; simp [coeff_C]
    · have h' : (0 : Exp) ≠ d+b := by
        intro he
        exact h0 (add_eq_zero.mp he.symm).2.symm
      simp [h0, h']
  | add P Q hp hq =>
    rw [hasse_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp h, hq h]
  | mul_X P i ih =>
    rw [hasse_mul_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_X',
      coeff_mul_X']
    by_cases hd : i ∈ d.support
    · have hb := disjoint_left.mp h hd
      rw [ite_eq_left hd, ite_eq_right hb, ite_eq_left (support_sum_iff.mpr (Or.inl hd)), show
        (AddMonoidAlgebra.coeff (0 : MP K)) d = 0 from rfl, add_zero,
        ih (h.mono_left Finsupp.support_tsub), tsub_add_eq_add_tsub (one_at hd)]
    · rw [ite_eq_right hd, zero_add]
      by_cases hb : i ∈ b.support
      · rw [ite_eq_left hb, ite_eq_left (support_sum_iff.mpr (Or.inr hb)), ih (h.mono_right Finsupp.support_tsub),
          add_tsub_assoc_of_le (one_at hb)]
      · rw [ite_eq_right hb, ite_eq_right (support_sum_iff.not.mpr (not_or.mpr ⟨hd,hb⟩))]
        rfl

end ABCHeight.Interpolation
