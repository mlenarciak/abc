import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The mixed dimension bound for two different degree vectors, the local
denominator identity, and the final rank comparison in Note 149.
The Subspace Theorem and the sequence field argument are external.
-/

namespace FloorGcd

/-- Normalize individual degrees by the side length of a monomial box.
The same coordinate cannot contribute to both boundary strips. -/
theorem mixed_boundary {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (bounds : ∀ i ∈ s, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i ≤ 1) :
    let A := ∏ i ∈ s, (1 - x i)
    let B := ∏ i ∈ s, (1 - y i)
    let C := ∏ i ∈ s, (1 - x i - y i)
    let U := ∑ i ∈ s, x i
    let V := ∑ i ∈ s, y i
    0 ≤ C ∧ C ≤ 1 ∧ 0 ≤ A-C ∧ A-C ≤ V ∧ 0 ≤ B-C ∧ B-C ≤ U ∧
      0 ≤ 1-A-B+C ∧ 1-A-B+C ≤ U*V - ∑ i ∈ s, x i * y i := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert i t hi ih =>
    obtain ⟨hx,hy,hxy⟩ := bounds i (Finset.mem_insert_self _ _)
    obtain ⟨hc,hle,ha,hav,hb,hbu,hpos,hbound⟩ :=
      ih (fun j hj => bounds j (Finset.mem_insert_of_mem hj))
    have hu : 0 ≤ 1-x i-y i := by linarith
    have hl : 0 ≤ 1-x i := by linarith
    have hr : 0 ≤ 1-y i := by linarith
    have ha' := mul_le_mul_of_nonneg_left hav hx
    have hb' := mul_le_mul_of_nonneg_left hbu hy
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ⟨mul_nonneg hu hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith [mul_nonneg hl ha]
    · nlinarith [mul_nonneg hx ha, mul_nonneg hy (sub_nonneg.mpr hle)]
    · nlinarith [mul_nonneg hr hb]
    · nlinarith [mul_nonneg hy hb, mul_nonneg hx (sub_nonneg.mpr hle)]
    · nlinarith [mul_nonneg hx ha, mul_nonneg hy hb]
    · linarith

/-- Outside log mass in a denominator after common factors cancel. -/
theorem local_mass (f g : ℝ) :
    max 0 (f-g) - max f g = -g := by
  rcases le_total f g with h|h
  · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring

/-- After division by the ambient dimension, the missing proportion is
at most C/N², and losing a row costs at most L·N. -/
theorem rank_limit (gain C L : ℝ) (hL : 0 ≤ L)
    (test : ∀ N : ℕ, 1 ≤ N → ∃ d : ℝ, 0 ≤ d ∧ d * (N:ℝ)^2 ≤ C ∧
       (1-d)*gain ≤ L * N * d) :
    gain ≤ 0 := by
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1 : ℝ) (C*(gain+L)/gain))
  have hone : (1:ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN0 : (0:ℝ) < N := by linarith
  obtain ⟨d,hd,hdc,hg⟩ := test N (by exact_mod_cast hone.le)
  have he : C*(gain+L) < N*gain :=
    (div_lt_iff₀ h).mp (lt_of_le_of_lt (le_max_right _ _) hN)
  have hbig := mul_le_mul_of_nonneg_right hdc (add_nonneg h.le hL)
  have hsmall := mul_le_mul_of_nonneg_left hg hN0.le
  have hdg := mul_nonneg (mul_nonneg hd h.le)
    (mul_nonneg hN0.le (sub_nonneg.mpr hone.le))
  linarith

end FloorGcd

#print axioms FloorGcd.mixed_boundary
#print axioms FloorGcd.local_mass
#print axioms FloorGcd.rank_limit
