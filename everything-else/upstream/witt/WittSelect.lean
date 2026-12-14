import WittArcCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma

/-!
# Choosing a leading term for the two degree estimates

For sufficiently large integer bases the weighted tail degrees of any finite
list of distinct tails separate them. The proof uses polynomials over the
integers even when the coefficient field has positive characteristic.
-/

noncomputable section

open Finset Filter
namespace ABCHeight.WittArc

private def recordTail (d : Exp) : Polynomial ℤ :=
  ∑ j ∈ d.support, Polynomial.C (if j = 0 then 0 else (d j : ℤ)) * Polynomial.X ^ j

private lemma coefficient_recordTail (d : Exp) {j : ℕ} (hj : 0 < j) :
    (recordTail d).coeff j = (d j : ℤ) := by
  rw [recordTail, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : j ∈ d.support
  · rw [sum_eq_single_of_mem j h]
    · simp [hj.ne']
    · intro r _ hr
      simp [Ne.symm hr]
  · have hd : d j = 0 := by simpa [Finsupp.mem_support_iff] using h
    rw [hd, Nat.cast_zero]
    exact sum_eq_zero fun r hr => ite_eq_right (by rintro rfl; exact h hr)

private lemma eval_recordTail (d : Exp) (n : ℕ) :
    (recordTail d).eval (n : ℤ) = ↑(tailWt n d) := by
  rw [recordTail, Polynomial.eval_finsetSum, tailWt, Finsupp.sum, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = 0 <;> simp [h, mul_comm]

private lemma separate (d e : Exp) : ∀ᶠ n : ℕ in atTop,
    tailWt n d = tailWt n e → ∀ j, 0 < j → d j = e j := by
  by_cases h : recordTail d = recordTail e
  · exact Eventually.of_forall fun _ _ j hj => Nat.cast_injective (R := ℤ) (by
      rw [← coefficient_recordTail d hj, h, coefficient_recordTail e hj])
  · have hf := Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr h)
    have hpre := hf.preimage (Nat.cast_injective (R := ℤ)).injOn
    obtain ⟨b, hb⟩ := hpre.bddAbove
    filter_upwards [eventually_gt_atTop b] with n hn
    intro he
    exact False.elim (hn.not_ge (hb (show (recordTail d - recordTail e).IsRoot (n : ℤ)
      from by rw [Polynomial.IsRoot, Polynomial.eval_sub, eval_recordTail,
        eval_recordTail, he, sub_self])))

theorem leading_eventually {k : Type*} [Field k] (p : ℕ)
    {I : Finset ℕ} {f : ℕ → MP k} (h : ∃ i d, Active I f i d) :
    ∀ᶠ N : ℕ in atTop, ∃ i d, Leading p N I f i d := by
  classical
  let T := I.sigma fun i => (f i).support
  let value := fun a : (i : ℕ) × Exp => Index p a.1 a.2
  obtain ⟨i, d, hid⟩ := h
  have ha : (⟨i, d⟩ : (i : ℕ) × Exp) ∈ T := mem_sigma.mpr hid
  have hsep : ∀ᶠ N : ℕ in atTop, ∀ a ∈ T, ∀ b ∈ T,
      tailWt N a.2 = tailWt N b.2 → ∀ j, 0 < j → a.2 j = b.2 j :=
    (T.eventually_all).mpr fun a _ => (T.eventually_all).mpr fun b _ => separate a.2 b.2
  filter_upwards [hsep] with N hn
  obtain ⟨a, haT, hmax⟩ := T.exists_max_image value ⟨_, ha⟩
  let U := T.filter fun b => value b = value a
  let deg := fun b : (i : ℕ) × Exp => tailWt N b.2
  obtain ⟨b, hbU, hdeg⟩ :=
    U.exists_max_image deg ⟨a, mem_filter.mpr ⟨haT, rfl⟩⟩
  let V := U.filter fun c => deg c = deg b
  obtain ⟨c, hcV, hmin⟩ :=
    V.exists_min_image (fun x => x.1) ⟨b, mem_filter.mpr ⟨hbU, rfl⟩⟩
  obtain ⟨hcU, hcb⟩ := mem_filter.mp hcV
  obtain ⟨hcT, hca⟩ := mem_filter.mp hcU
  refine ⟨c.1, c.2, mem_sigma.mp hcT, ?_⟩
  intro r e hre
  let z : (i : ℕ) × Exp := ⟨r, e⟩
  have hz : z ∈ T := mem_sigma.mpr hre
  refine ⟨show value z ≤ value c by rw [hca]; exact hmax z hz, ?_⟩
  intro heq
  have hzu : z ∈ U := mem_filter.mpr ⟨hz, Eq.trans heq hca⟩
  refine ⟨show deg z ≤ deg c by rw [hcb]; exact hdeg z hzu, ?_⟩
  intro hh
  exact ⟨hn z hz c hcT hh, hmin z (mem_filter.mpr ⟨hzu, Eq.trans hh hcb⟩)⟩

end ABCHeight.WittArc
