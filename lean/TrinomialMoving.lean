import Mathlib.Tactic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Moving numerator controls for the trinomial cover.
These lemmas give the local scaling and separability check, and show that
the cyclotomic ratio has valuation one in multiplicative notation whenever
the argument does not have valuation one and the fixed normalizers are units.
-/

namespace TrinomialMoving
open Polynomial

section Local
variable {K : Type*} [Field K]

theorem scaling_identity (m : ℕ) {u z c b : K} (hu : u ≠ 0) :
    u^(m+1) * ((z/u)^(m+1) + c/u^m * (z/u) - b) =
      z^(m+1)+c*z-b*u^(m+1) := by
  rw [div_pow, pow_succ u]
  field_simp

theorem simple_reduction (m : ℕ) (hm : 0 < m) (hmK : (m:K) ≠ 0)
    {c z : K} (hc : c ≠ 0) (hz : z^(m+1)+c*z=0) :
    ((m:K)+1)*z^m+c ≠ 0 := by
  by_cases h : z = 0
  · simpa [h, hm.ne'] using hc
  have he : z^m + c = 0 := by
    apply (mul_eq_zero.mp _).resolve_right h
    rw [add_mul, ← pow_succ, hz]
  rw [eq_neg_of_add_eq_zero_left he]
  convert neg_ne_zero.mpr (mul_ne_zero hmK hc) using 1
  ring

end Local

section Values
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem integer_le_one (z : ℤ) : v (z:K) ≤ 1 := by
  have hn : ∀ n : ℕ, v (n:K) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (map_add_le_max v _ _).trans (max_le ih (le_of_eq v.map_one))
  cases z with
  | ofNat n => simpa using hn n
  | negSucc n =>
    rw [Int.cast_negSucc, v.map_neg]
    simpa using hn (n+1)

theorem polynomial_valuation {P : ℤ[X]} (hp : P.Monic) (hc : P.coeff 0 = 1)
    {z : K} (hz : v z ≠ 1) :
    v (P.eval₂ (Int.castRingHom K) z) = (max 1 (v z)) ^ P.natDegree := by
  let f := fun i : ℕ => ((P.coeff i : ℤ) : K) * z^i
  rw [eval₂_eq_sum_range]
  change v (∑ i ∈ Finset.range (P.natDegree+1), f i) = _
  have hb (i : ℕ) : v (f i) ≤ v z ^ i := by
    unfold f
    rw [v.map_mul, v.map_pow]
    simpa using mul_le_mul_left (integer_le_one v (P.coeff i)) (v z ^ i)
  rcases lt_or_gt_of_ne hz with hl | hg
  · have hh : v (f 0) = 1 := by simp [f, hc]
    rw [max_eq_left hl.le, one_pow, ← hh]
    apply v.map_sum_eq_of_lt (by simp)
    intro i hi
    rw [hh]
    have hi0 : i ≠ 0 := by simpa using (Finset.mem_sdiff.mp hi).2
    exact (hb i).trans_lt (pow_lt_one₀ zero_le hl hi0)
  · have hh : v (f P.natDegree) = v z ^ P.natDegree := by
      simp [f, hp.coeff_natDegree, v.map_pow]
    rw [max_eq_right hg.le, ← hh]
    apply v.map_sum_eq_of_lt (by simp)
    intro i hi
    rw [hh]
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    exact (hb i).trans_lt (pow_lt_pow_right₀ hg (by omega))

theorem cyclotomic_valuation {j : ℕ} (hj : 1 < j)
    {z : K} (hz : v z ≠ 1) :
    v ((cyclotomic j K).eval z) = (max 1 (v z)) ^ j.totient := by
  have he := polynomial_valuation v (cyclotomic.monic j ℤ)
    (cyclotomic_coeff_zero ℤ hj) hz
  rw [← eval_map, map_cyclotomic, natDegree_cyclotomic] at he
  exact he
noncomputable def normPhi (j : ℕ) (z : K) :=
  (cyclotomic j K).eval z / (cyclotomic j K).eval 1

noncomputable def contact (i j : ℕ) (z : K) :=
  (normPhi j z) ^ i.totient / (normPhi i z) ^ j.totient

theorem aligned_valuation {i j : ℕ} (hi : 1 < i) (hj : 1 < j)
    (hi1 : v ((cyclotomic i K).eval 1) = 1)
    (hj1 : v ((cyclotomic j K).eval 1) = 1) {z : K} (hz : v z ≠ 1) :
    v (contact i j z) = 1 := by
  unfold contact normPhi
  rw [map_div₀, v.map_pow, v.map_pow, map_div₀, map_div₀, hi1, hj1, div_one, div_one,
      cyclotomic_valuation v hj hz, cyclotomic_valuation v hi hz,
      ← pow_mul, ← pow_mul, mul_comm j.totient i.totient, div_self]
  exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

end Values
section Exceptions

noncomputable def U (j : ℕ) : ℂ[X] :=
  cyclotomic j ℂ * C (((cyclotomic j ℂ).eval 1)⁻¹)

theorem cyclo_one_ne {j : ℕ} (hj : 1 < j) : (cyclotomic j ℂ).eval 1 ≠ 0 := by
  intro h
  have he : IsPrimitiveRoot (1 : ℂ) j :=
    (isRoot_cyclotomic_iff_charZero (by omega : 0 < j)).mp h
  have h1 : IsPrimitiveRoot (1 : ℂ) 1 :=
    (isRoot_cyclotomic_iff_charZero (by omega : 0 < 1)).mp (by simp [IsRoot.def])
  exact hj.ne (h1.unique he)

theorem eval_U (j : ℕ) (y : ℂ) : (U j).eval y = normPhi j y := by
  rw [U, normPhi, eval_mul, eval_C, div_eq_mul_inv]

theorem eval_U_one {j : ℕ} (hj : 1 < j) : (U j).eval 1 = 1 := by
  rw [eval_U, normPhi, div_self (cyclo_one_ne hj)]

theorem eval_U_eq_zero {j : ℕ} (hj : 1 < j) (z : ℂ) :
    (U j).eval z = 0 ↔ IsPrimitiveRoot z j := by
  rw [eval_U, normPhi, div_eq_zero_iff, or_iff_left (cyclo_one_ne hj),
      ← IsRoot.def, isRoot_cyclotomic_iff_charZero (by omega : 0 < j)]

noncomputable def side (s : Finset ℕ) (i : ℕ) (u v : ℕ → ℕ) : ℂ[X] :=
  ∏ j ∈ s, (U j)^(i.totient * u j) * (U i)^(j.totient * v j)

theorem distinct_sides {s : Finset ℕ} {i j : ℕ}
    (hi : 1 < i) (his : i ∉ s) (hs : ∀ l ∈ s, 1 < l) (hj : j ∈ s)
    {u v : ℕ → ℕ} (hu : 0 < u j) (hv : v j = 0) :
    side s i u v ≠ side s i v u := by
  have hj0 := hs j hj
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z j :=
    ⟨_, Complex.isPrimitiveRoot_exp j (by omega)⟩
  have hz1 : (side s i u v).eval z = 0 := by
    rw [side, eval_prod]
    apply Finset.prod_eq_zero hj
    have hi0 := Nat.totient_pos.mpr (by omega : 0 < i)
    rw [eval_mul, eval_pow, (eval_U_eq_zero hj0 z).mpr hz,
        zero_pow (Nat.mul_pos hi0 hu).ne', zero_mul]
  have hz2 : (side s i v u).eval z ≠ 0 := by
    rw [side, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl
    rw [eval_mul, eval_pow, eval_pow]
    apply mul_ne_zero
    · by_cases he : l = j
      · simp [he, hv]
      apply pow_ne_zero
      intro hh
      exact he (((eval_U_eq_zero (hs l hl) z).mp hh).unique hz)
    · apply pow_ne_zero
      intro hh
      have he := ((eval_U_eq_zero hi z).mp hh).unique hz
      exact his (he.symm ▸ hj)
  intro h
  exact hz2 (h ▸ hz1)

theorem finite_ratio_exceptions {s : Finset ℕ} {i j : ℕ}
    (hi : 1 < i) (his : i ∉ s) (hs : ∀ l ∈ s, 1 < l) (hj : j ∈ s)
    {e : ℕ → ℤ} (he : e j ≠ 0) :
    Set.Finite {y : ℂ |
      let u := fun l => (e l).toNat
      let v := fun l => (-(e l)).toNat
      (side s i u v).eval y = (side s i v u).eval y} := by
  let u := fun l => (e l).toNat
  let v := fun l => (-(e l)).toNat
  have hne : side s i u v ≠ side s i v u := by
    rcases lt_or_gt_of_ne he with hlt | hgt
    · exact (distinct_sides hi his hs hj (by unfold v; omega : 0 < v j)
        (by unfold u; omega : u j = 0)).symm
    · exact distinct_sides hi his hs hj (by unfold u; omega) (by unfold v; omega)
  apply (finite_setOf_isRoot (sub_ne_zero.mpr hne)).subset
  intro y hy
  rw [Set.mem_setOf, IsRoot.def, eval_sub, sub_eq_zero]
  exact hy

end Exceptions
end TrinomialMoving
