import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Arithmetic, congruence and contact components of the trinomial cover.
The determinant, the analytic class number argument and the local field
discriminant bound are separate mathematical inputs.
-/
namespace TrinomialParameters

theorem dyadic_totient {h L : ℕ} (hL : 2 < L) (hs : Squarefree h)
    (hh : ∀ p ∈ h.primeFactors, L ≤ p ∧ p < 2*L) :
    Nat.Coprime h.totient h := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_of_dvd
  intro q hq hqd hqh
  have hqf := Nat.mem_primeFactors.mpr ⟨hq,hqh,hs.ne_zero⟩
  have hp0 := hh p hp
  have hq0 := hh q hqf
  have hp1 := Nat.prime_of_mem_primeFactors hp
  have hpo := hp1.eq_two_or_odd
  have hqo := hq.eq_two_or_odd
  obtain ⟨j,hj⟩ := hqd
  have hj1 : j = 1 := by
    by_cases hj0 : j = 0
    · simp [hj0] at hj
      omega
    by_contra hn
    have hu := Nat.mul_le_mul_left q (show 2 ≤ j by omega)
    omega
  rw [hj1, mul_one] at hj
  omega

theorem choose_parameter {h A : ℕ} (hh : 1 < h) (he : Nat.Coprime h.totient h)
    (hc : Nat.Coprime A h) :
    ∃ t : ℕ, 0 < t ∧ t < h ∧ h ∣ 1 + A*t^h := by
  haveI : NeZero h := ⟨by omega⟩
  have hu : Nat.Coprime (Nat.card (ZMod h)ˣ) h := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  let a := ZMod.unitOfCoprime A hc
  obtain ⟨z,hz⟩ := hu.pow_left_bijective.surjective (-a⁻¹)
  set t := (z : ZMod h).val
  have hd : h ∣ 1 + A*t^h := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
       Nat.cast_pow, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime A hc]
    have hz' : z^h = -a⁻¹ := hz
    have hn : a * z^h = -1 := by rw [hz', mul_neg, mul_inv_cancel]
    have hk := congrArg (fun u : (ZMod h)ˣ => (u : ZMod h)) hn
    have hka : (ZMod.unitOfCoprime A hc : ZMod h) * (z : ZMod h)^h = -1 := by
      simpa [a] using hk
    exact (congrArg (fun u : ZMod h => 1 + u) hka).trans (add_neg_cancel _)
  refine ⟨t, ?_, ZMod.val_lt _, hd⟩
  by_contra! h0
  have ht := Nat.eq_zero_of_le_zero h0
  rw [ht, zero_pow (by omega : h ≠ 0), mul_zero, add_zero] at hd
  exact (not_le_of_gt hh) (Nat.le_of_dvd Nat.one_pos hd)

theorem difference_of_residues {h d : ℤ} (hd : h ∣ d) (n : ℤ) :
    h ∣ n % h - n % d := by
  have he : n%h - n%d = d * (n/d) - h * (n/h) := by
    linarith [Int.emod_add_mul_ediv n h, Int.emod_add_mul_ediv n d]
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)

section Elements
variable {K : Type*} [Field K]

theorem floor_power {a : K} (ha : a ≠ 0) (n : ℤ) (d : ℕ) :
    a ^ n = a ^ (n % d) * (a ^ (n / d))^d := by
  rw [← zpow_natCast (a ^ (n / d)), ← zpow_mul, ← zpow_add₀ ha, mul_comm (n / d)]
  rw [Int.emod_add_mul_ediv]

theorem residue_power {a : K} (ha : a ≠ 0) (n : ℤ) {h d : ℕ} (hhd : h ∣ d) :
    a ^ (n % h) = a ^ (n % d) * (a ^ ((n % h - n % d) / h)) ^ h := by
  have hh : (h : ℤ) ∣ d := by exact_mod_cast hhd
  have ht := difference_of_residues hh n
  rw [← zpow_natCast (a ^ ((n % h - n % d) / h)), ← zpow_mul, ← zpow_add₀ ha,
      Int.ediv_mul_cancel ht]
  congr 1
  abel

theorem signed_parameter_identities {ι : Type*} (s : Finset ι)
    (a : ι → K) (n : ι → ℤ) (ha : ∀ i ∈ s, a i ≠ 0)
    {h d : ℕ} (hhd : h ∣ d) (hh : Odd h)
    (ε t : K) (he : ε^2 = 1) :
    let A₀ := ∏ i ∈ s, (a i)^(n i % h)
    let A := ε * ∏ i ∈ s, (a i)^(n i % d)
    let B := ε * t * ∏ i ∈ s, (a i)^((n i % h - n i % d) / h)
    let x := ∏ i ∈ s, (a i)^(n i / d)
    (ε * ∏ i ∈ s, (a i)^(n i)) = A*x^d ∧ A*B^h = A₀*t^h := by
  dsimp only
  constructor
  · rw [mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply congrArg (ε * ·)
    apply Finset.prod_congr rfl
    intro i hi
    exact floor_power (ha i hi) _ _
  have hε : ε ^ h = ε := by
    obtain ⟨k,hk⟩ := hh
    rw [hk, pow_succ, pow_mul, he, one_pow, one_mul]
  have hprod :
      (∏ i ∈ s, (a i)^(n i % h)) =
        (∏ i ∈ s, (a i)^(n i % d)) *
        (∏ i ∈ s, (a i)^((n i % h - n i % d) / h))^h := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact residue_power (ha i hi) _ hhd
  rw [hprod, mul_pow, mul_pow, hε]
  nth_rw 2 [← one_mul (t^h)]
  rw [← he]
  ring

theorem normalized_contact {m h r : ℕ} {A B x z : K}
    (he : r*h = m+1) (hB : A*B^h = (m:K))
    (hA : A ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (ht : A*x*z^(m+1) + ((m:K)+1)*z - m*x = 0) :
    1 - (B/z^r)^h = -((m:K)+1) / (A*x*z^m) := by
  rw [div_pow, ← pow_mul, he]
  have hp : A*x*z^m ≠ 0 := by positivity
  apply (eq_div_iff hp).mpr
  rw [pow_succ]
  field_simp
  linear_combination ht - x*hB

end Elements

section Polynomial
open Polynomial
variable {K : Type*} [Field K]

noncomputable def factor (K : Type*) [Field K] (j : ℕ) : K[X] :=
  (if j = 1 then (-1 : K[X]) else 1) * cyclotomic j K

theorem factor_at_zero {j : ℕ} (hj : 0 < j) : (factor K j).eval 0 = 1 := by
  by_cases hj1 : j = 1
  · simp [factor, hj1, cyclotomic_one]
  rw [factor, if_neg hj1, one_mul, ← coeff_zero_eq_eval_zero,
      cyclotomic_coeff_zero K (by omega : 1 < j)]

theorem cyclotomic_product {h : ℕ} (hh : 0 < h) (y : K) :
    (∏ j ∈ h.divisors, (factor K j).eval y) = 1 - y^h := by
  have he : (∏ j ∈ h.divisors, (if j = 1 then (-1 : K[X]) else 1)) = -1 := by
    rw [Finset.prod_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hh.ne')]
    · simp
    · intro j _ hj
      exact if_neg hj
  rw [← eval_prod]
  unfold factor
  rw [Finset.prod_mul_distrib, he, prod_cyclotomic_eq_X_pow_sub_one hh K]
  simp

theorem factor_is_unit {R : Type*} [CommMonoid R] {h j : ℕ} {u : ℕ → R}
    (hu : IsUnit (∏ i ∈ h.divisors, u i)) (hj : j ∈ h.divisors) : IsUnit (u j) :=
  isUnit_of_dvd_unit (Finset.dvd_prod_of_mem u hj) hu

theorem root_criterion {j : ℕ} (hj : 0 < j) (z : ℂ) :
    (factor ℂ j).eval z = 0 ↔ IsPrimitiveRoot z j := by
  rw [← isRoot_cyclotomic_iff_charZero hj, IsRoot.def]
  unfold factor
  split_ifs <;> simp

noncomputable def polyProduct (h : ℕ) (u : ℕ → ℕ) : ℂ[X] :=
  ∏ i ∈ h.divisors, (factor ℂ i)^(u i)

theorem product_distinguished {h j : ℕ} (hj : j ∈ h.divisors)
    {u v : ℕ → ℕ} (hu : 0 < u j) (hv : v j = 0) :
    polyProduct h u ≠ polyProduct h v := by
  have hj0 := Nat.pos_of_mem_divisors hj
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z j :=
    ⟨_, Complex.isPrimitiveRoot_exp j hj0.ne'⟩
  have h1 : (polyProduct h u).eval z = 0 := by
    rw [polyProduct, eval_prod]
    apply Finset.prod_eq_zero hj
    rw [eval_pow, (root_criterion hj0 z).mpr hz, zero_pow hu.ne']
  have h2 : (polyProduct h v).eval z ≠ 0 := by
    rw [polyProduct, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    by_cases he : i = j
    · simp [he, hv]
    rw [eval_pow]
    apply pow_ne_zero
    intro hh
    exact he (((root_criterion (Nat.pos_of_mem_divisors hi) z).mp hh).unique hz)
  intro h
  exact h2 (h ▸ h1)

theorem finite_exceptional_values {h j : ℕ} (hj : j ∈ h.divisors)
    {e : ℕ → ℤ} (he : e j ≠ 0) :
    Set.Finite {y : ℂ |
      (∏ i ∈ h.divisors, ((factor ℂ i).eval y) ^ (e i).toNat) =
      (∏ i ∈ h.divisors, ((factor ℂ i).eval y) ^ (-(e i)).toNat)} := by
  let u := fun i => (e i).toNat
  let v := fun i => (-(e i)).toNat
  have hne : polyProduct h u ≠ polyProduct h v := by
    rcases lt_or_gt_of_ne he with hlt | hgt
    · exact (product_distinguished hj (by unfold v; omega : 0 < v j)
        (by unfold u; omega : u j = 0)).symm
    · exact product_distinguished hj (by unfold u; omega) (by unfold v; omega)
  apply (finite_setOf_isRoot (sub_ne_zero.mpr hne)).subset
  intro y hy
  simp only [Set.mem_setOf_eq, IsRoot.def, eval_sub, polyProduct, eval_prod, eval_pow,
             sub_eq_zero, u, v]
  exact hy

end Polynomial
end TrinomialParameters
