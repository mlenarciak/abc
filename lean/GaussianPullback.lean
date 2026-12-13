import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Polynomial.Mirror
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The irreducible pullbacks used in Note 149. Over the Gaussian integers
one factor is Eisenstein at 3+2i. Conjugation rules out a nontrivial
rational factorization of the product. We pass through the monic reciprocal.
-/

namespace GaussianPullback

open Polynomial Zsqrtd

noncomputable section

private def z : GaussianInt := ⟨3, 2⟩
private def j : GaussianInt := ⟨0, 1⟩

private theorem norm_obstruction {a : GaussianInt} (h : ¬ (13 : ℤ) ∣ a.norm) :
    ¬ z ∣ a := by
  rintro ⟨b, rfl⟩
  apply h
  rw [norm_mul]
  exact ⟨b.norm, rfl⟩

private theorem z_prime : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · rw [← norm_eq_one_iff]
    change (13 : ℕ) ≠ 1
    decide
  intro a b hab
  rw [← norm_eq_one_iff, ← norm_eq_one_iff]
  have h : a.norm.natAbs * b.norm.natAbs = 13 := by
    rw [← Int.natAbs_mul, ← norm_mul, ← hab]
    rfl
  rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (show a.norm.natAbs ∣ 13 from
      ⟨b.norm.natAbs,h.symm⟩) with ha | ha
  · exact Or.inl ha
  right
  rw [ha] at h
  omega

private def c (r : ℕ) : GaussianInt := j * (13 * 29^r)

private theorem c_split (r : ℕ) :
    c r = z * (star z * (j * 29^r)) := by
  have he : z * star z = 13 := by rfl
  unfold c
  rw [← mul_assoc z, he]
  ring

private theorem c_once (r : ℕ) : ¬ z^2 ∣ c r := by
  have hz : ¬ z ∣ star z := by
    intro h
    have hu : z ∣ z + star z := dvd_add dvd_rfl h
    exact norm_obstruction (a := z + star z) (by change ¬ (13 : ℤ) ∣ 36; decide) hu
  have hj : ¬ z ∣ j := norm_obstruction (by change ¬ (13 : ℤ) ∣ 1; decide)
  have hq : ¬ z ∣ 29 := norm_obstruction (by change ¬ (13 : ℤ) ∣ 841; decide)
  rw [sq, c_split, mul_dvd_mul_iff_left z_prime.ne_zero]
  intro h
  have h' := (z_prime.dvd_or_dvd h).resolve_left hz
  exact hq (z_prime.dvd_of_dvd_pow ((z_prime.dvd_or_dvd h').resolve_left hj))

private theorem first_factor {e : ℕ} (he : 0 < e) (r : ℕ) :
    Irreducible (X^e + C (c r)) := by
  have hp := (Ideal.span_singleton_prime z_prime.ne_zero).mpr z_prime
  have hm := monic_X_pow_add_C (c r) he.ne'
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact hp.one_notMem
  · intro l hl
    rw [degree_X_pow_add_C he, Nat.cast_lt] at hl
    rw [coeff_add, coeff_X_pow, if_neg hl.ne, zero_add, coeff_C]
    split
    · rw [Ideal.mem_span_singleton, c_split]
      exact dvd_mul_right _ _
    · exact Ideal.zero_mem _
  · rw [degree_X_pow_add_C he]
    exact_mod_cast he
  · rw [coeff_add, coeff_X_pow, if_neg he.ne, zero_add, coeff_C_zero,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact c_once r

private theorem c_nonzero (r : ℕ) : c r ≠ 0 := by
  intro h
  apply c_once r
  rw [h]
  exact dvd_zero _

private theorem c_star (r : ℕ) : starRingEnd GaussianInt (c r) = -c r := by
  have hj : starRingEnd GaussianInt j = -j := by rfl
  simp only [c, map_mul, map_pow, map_ofNat, hj, neg_mul]

private theorem c_sq (r : ℕ) : (c r)^2 = -((13 * 29^r : GaussianInt)^2) := by
  have hj : j^2 = -1 := by rw [sq]; rfl
  rw [c, mul_pow, hj, neg_one_mul]

private abbrev toG := Int.castRingHom GaussianInt

private theorem fixed_dvd {r e : ℕ} {a : ℤ[X]} (ha : a.Monic)
    (h : a.map toG ∣ X^e - C (c r)) : a.natDegree = 0 := by
  have h' := Polynomial.map_dvd (starRingEnd GaussianInt) h
  have hf : (starRingEnd GaussianInt).comp toG = toG := Subsingleton.elim _ _
  rw [map_map, hf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, c_star,
    map_neg, sub_neg_eq_add] at h'
  have hu : a.map toG ∣ C (c r + c r) := by
    convert dvd_sub h' h using 1
    rw [map_add]
    ring
  have hv : c r + c r ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (c_nonzero r)
  have hd := natDegree_le_of_dvd hu (C_ne_zero.mpr hv)
  rw [ha.natDegree_map, natDegree_C] at hd
  exact Nat.eq_zero_of_le_zero hd

private theorem product_eq {e r : ℕ} {a b : ℤ[X]}
    (h : a*b = X^(2*e) + C ((13 * 29^r : ℤ)^2)) :
    a.map toG * b.map toG = (X^e + C (c r)) * (X^e - C (c r)) := by
  rw [← Polynomial.map_mul, h, Polynomial.map_add, Polynomial.map_pow, map_X, map_C,
      ← sq_sub_sq, ← map_pow, c_sq]
  simp [toG, mul_comm 2 e, pow_mul]

private theorem other_factor {e r : ℕ} (he : 0 < e) {a b : ℤ[X]} (hb : b.Monic)
    (h : a.map toG * b.map toG = (X^e + C (c r)) * (X^e - C (c r)))
    (ha : X^e + C (c r) ∣ a.map toG) : b.natDegree = 0 := by
  obtain ⟨u,hu⟩ := ha
  rw [hu,mul_assoc] at h
  have heq := mul_left_cancel₀ (first_factor he r).ne_zero h
  exact fixed_dvd hb (heq ▸ dvd_mul_left _ _ : b.map toG ∣ X^e - C (c r))

/-- The monic reciprocal of the pullback at n = e·l + r is irreducible. -/
theorem reciprocal {e : ℕ} (he : 0 < e) (r : ℕ) :
    Irreducible (X^(2*e) + C ((13 * 29^r : ℚ)^2)) := by
  have hn : 2*e ≠ 0 := by omega
  have hm := monic_X_pow_add_C ((13 * 29^r : ℤ)^2) hn
  have hi : Irreducible (X^(2*e) + C ((13 * 29^r : ℤ)^2)) := by
    rw [hm.irreducible_iff_natDegree]
    refine ⟨?_, ?_⟩
    · intro h
      exact hn (by simpa only [natDegree_X_pow_add_C, natDegree_one] using congrArg natDegree h)
    intro a b ha hb h
    have h' := product_eq h
    have hd : X^e + C (c r) ∣ a.map toG * b.map toG := h'.symm ▸ dvd_mul_right _ _
    rcases (first_factor he r).prime.dvd_or_dvd hd with h1|h2
    · exact Or.inr (other_factor he hb h' h1)
    · exact Or.inl (other_factor he ha ((mul_comm _ _).trans h') h2)
  simpa only [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom,
    Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

private def mirrorEquiv : ℚ[X] ≃* ℚ[X] where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  map_mul' p q := mirror_mul_of_domain p q

/-- All positive-degree power pullbacks with arbitrary residue shift. -/
theorem pullback {e : ℕ} (he : 0 < e) (r : ℕ) :
    Irreducible (1 + C ((13 * 29^r : ℚ)^2) * X^(2*e)) := by
  let a := (13 * 29^r : ℚ)^2
  have ha : a ≠ 0 := by unfold a; positivity
  have ht : (X^(2*e) + C a).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    rw [coeff_add, coeff_X_pow, if_neg (by omega : 0 ≠ 2*e), zero_add, coeff_C_zero]
    exact ha
  have hr : reverse (X^(2*e) : ℚ[X]) = 1 := by
    have hu := reverse_mul_X_pow (C (1 : ℚ)) (2*e)
    rw [reverse_C, C_1, one_mul] at hu
    exact hu
  have hi : Irreducible (mirrorEquiv (X^(2*e) + C a)) :=
    (MulEquiv.irreducible_iff mirrorEquiv).mpr (reciprocal he r)
  change Irreducible ((X^(2*e) + C a).mirror) at hi
  rw [mirror, ht, pow_zero, mul_one, reverse_add_C, hr, natDegree_X_pow] at hi
  exact hi

end

end GaussianPullback

#print axioms GaussianPullback.reciprocal
#print axioms GaussianPullback.pullback
