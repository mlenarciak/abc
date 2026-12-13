import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
The cyclic subgroup case of Hanson–Petridis, Theorem 1.2.
If all sums of two elements in a subgroup of a prime field lie in one
coset of the d-th roots of unity, the subgroup size squared is at most d.
The proof uses an auxiliary polynomial and Taylor coefficients.
-/

open Polynomial

namespace LucasSubgroupPolynomial

section Polynomial
variable {K : Type*} [Field K] [DecidableEq K] {g : K} {m d : ℕ}

private def orbit (g : K) (m : ℕ) : Finset K :=
  (Finset.range m).image (fun i => g ^ i)

omit [DecidableEq K] in
private theorem inj (hg : orderOf g = m) :
    Set.InjOn (fun i : ℕ => g ^ i) (↑(Finset.range m)) := by
  rw [← hg]
  simpa using (pow_injOn_Iio_orderOf (x := g))

private theorem moment (hg : orderOf g = m) {k : ℕ} (hk : 0 < k) (hm : k ≤ m) :
    ∑ y ∈ orbit g m, y ^ k = if k = m then (m : K) else 0 := by
  have he : g ^ m = 1 := by rw [← hg, pow_orderOf_eq_one]
  rw [orbit, Finset.sum_image (inj hg)]
  simp_rw [← pow_mul, mul_comm _ k, pow_mul]
  split
  · next h => subst k; simp [he]
  · next h =>
    have hne : g ^ k ≠ 1 := by
      intro hk'
      have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hk'
      rw [hg] at hdiv
      exact h (le_antisymm hm (Nat.le_of_dvd hk hdiv))
    rw [geom_sum_eq hne, ← pow_mul, mul_comm k m, pow_mul, he, one_pow, sub_self, zero_div]

private noncomputable def aux (s : Finset K) (n : ℕ) : K[X] :=
  ∑ y ∈ s, C y * (X + C y) ^ n

omit [DecidableEq K] in
private theorem aux_coeff (s : Finset K) (n k : ℕ) :
    (aux s n).coeff k = (∑ y ∈ s, y ^ (n - k + 1)) * (n.choose k : K) := by
  rw [aux, finsetSum_coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [coeff_C_mul, coeff_X_add_C_pow, pow_succ]
  ring

private theorem aux_small (hg : orderOf g = m) (hm : 1 < m) {j : ℕ} (hj : j < m) :
    aux (orbit g m) (m - 1 - j) = if j = 0 then C (m : K) else 0 := by
  ext i
  rw [aux_coeff, moment hg (by omega) (by omega)]
  by_cases hj0 : j = 0
  · subst j
    by_cases hi : i = 0
    · subst i
      simp [show m - 1 + 1 = m by omega]
    · simp [hi, show m - 1 - i + 1 ≠ m by omega]
  · simp [hj0, show m - 1 - j - i + 1 ≠ m by omega]

omit [DecidableEq K] in
private theorem aux_taylor (s : Finset K) (n k : ℕ) (x : K) :
    (taylor x (aux s n)).coeff k = (aux s (n-k)).eval x * (n.choose k : K) := by
  rw [aux, map_sum, finsetSum_coeff, aux, eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [taylor_mul, taylor_C, taylor_pow, map_add, taylor_X, taylor_C,
    add_assoc, ← map_add, coeff_C_mul, coeff_X_add_C_pow]
  simp [mul_assoc]

omit [DecidableEq K] in
private theorem translate_dvd (f : K[X]) (x : K) (m : ℕ)
    (h : ∀ j < m, (taylor x f).coeff j = 0) : (X - C x) ^ m ∣ f := by
  obtain ⟨a, ha⟩ := X_pow_dvd_iff.mpr h
  refine ⟨taylor (-x) a, ?_⟩
  have he := congrArg (taylor (-x)) ha
  simpa only [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_X_pow,
    map_neg, sub_eq_add_neg] using he

private theorem aux_roots (hg : orderOf g = m) (hm : 1 < m) {x z : K}
    (hs : ∀ y ∈ orbit g m, (x + y) ^ d = z) :
    (X - C x) ^ m ∣ aux (orbit g m) (d + (m - 1)) - C (z * (m : K)) := by
  apply translate_dvd
  intro j hj
  rw [map_sub, taylor_C, coeff_sub, aux_taylor, coeff_C, sub_eq_zero]
  have hev : (aux (orbit g m) (d + (m - 1) - j)).eval x =
      z * (aux (orbit g m) (m - 1 - j)).eval x := by
    rw [aux, aux, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
    rw [show d + (m - 1) - j = d + (m - 1 - j) by omega, pow_add, hs y hy]
    ring
  rw [hev, aux_small hg hm hj]
  by_cases hj0 : j = 0
  · subst j; simp
  · simp [hj0]

private theorem aux_degree (hg : orderOf g = m) (hm : 1 < m) (z : K) :
    (aux (orbit g m) (d + (m - 1)) - C z).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_sub, aux_coeff, moment hg (by omega) (by omega), coeff_C]
  simp [show d + (m - 1) - k + 1 ≠ m by omega, show k ≠ 0 by omega]

end Polynomial

section Prime
variable {q d m : ℕ} [Fact q.Prime] {g : ZMod q}

private theorem choose_ne (hd : d + (m - 1) < q) :
    ((d + (m - 1)).choose d : ZMod q) ≠ 0 := by
  intro h
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hfac : q ∣ (d + (m - 1)).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d (m - 1))]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
  exact (not_le_of_gt hd) ((Nat.Prime.dvd_factorial (Fact.out : q.Prime)).mp hfac)

/-- A single value for the d-th powers of all subgroup sums gives m² ≤ d. -/
theorem sum_powers (hg : orderOf g = m) (hm : 1 < m) (hd : 0 < d)
    (hq : d + (m - 1) < q) (z : ZMod q)
    (hs : ∀ i < m, ∀ j < m, (g ^ i + g ^ j) ^ d = z) :
    m ^ 2 ≤ d := by
  let s := orbit g m
  let f := aux s (d + (m - 1)) - C (z * (m : ZMod q))
  have hf : f ≠ 0 := by
    intro hf
    have hc : f.coeff d = 0 := by rw [hf, coeff_zero]
    unfold f s at hc
    rw [coeff_sub, aux_coeff, moment hg (by omega) (by omega), coeff_C] at hc
    have hm0 : (m : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp [show m - 1 + 1 = m by omega, hd.ne', hm0,
      choose_ne hq] at hc
  have hr (x : ZMod q) (hx : x ∈ s) : m ≤ f.roots.count x := by
    rw [count_roots, le_rootMultiplicity_iff hf]
    apply aux_roots hg hm
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hs i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have hc : s.card = m := by
    unfold s orbit
    rw [Finset.card_image_of_injOn (inj hg), Finset.card_range]
  calc
    m ^ 2 = ∑ _ ∈ s, m := by rw [Finset.sum_const, hc, smul_eq_mul, pow_two]
    _ ≤ ∑ x ∈ s, f.roots.count x := Finset.sum_le_sum hr
    _ ≤ ∑ x, f.roots.count x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = f.roots.card := Multiset.sum_count_eq_card (fun x _ => Finset.mem_univ x)
    _ ≤ f.natDegree := card_roots' f
    _ ≤ d := aux_degree hg hm _

/-- Constant sign on all translates of one, including the identity. -/
theorem constant_sign (hg : g ≠ 0) (hor : orderOf g = m) (hm : 1 < m)
    (ho : Odd m) (hq : q ≠ 2) (s : ℤ)
    (hs : ∀ k : ℕ, quadraticChar (ZMod q) (1 + g ^ k) = s) :
    2 * m ^ 2 + 1 ≤ q := by
  have hp := (Fact.out : q.Prime)
  have hodd := hp.odd_of_ne_two hq
  have hqeq : q / 2 * 2 = q - 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hd : m ∣ q / 2 := by
    apply (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_right
    rw [hqeq, ← hor, orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one hg
  have hpos : 0 < q / 2 := by have := hp.two_le; omega
  have hmle := Nat.le_of_dvd hpos hd
  have hpwr : g ^ (q/2) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hor]
    exact hd
  have he (k : ℕ) : (1 + g ^ k) ^ (q/2) = (s : ZMod q) := by
    have hc : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have h := quadraticChar_eq_pow_of_char_ne_two' hc (1 + g ^ k)
    rw [hs, ZMod.card] at h
    exact h.symm
  have hsum : ∀ i < m, ∀ j < m, (g ^ i + g ^ j) ^ (q/2) = (s : ZMod q) := by
    intro i hi j _
    have hid : g ^ i + g ^ j = g ^ i * (1 + g ^ (m - i + j)) := by
      rw [mul_add, mul_one, ← pow_add, ← add_assoc, Nat.add_sub_of_le hi.le, pow_add,
        show g ^ m = 1 by rw [← hor, pow_orderOf_eq_one], one_mul]
    rw [hid, mul_pow, he, ← pow_mul, mul_comm i (q / 2), pow_mul, hpwr, one_pow, one_mul]
  have h := sum_powers hor hm hpos (by omega) s hsum
  omega

/-- The diagonal agrees with the prescribed off-diagonal sign. This
improves the projective bound from m² to 2m² + 1 over prime fields. -/
theorem split_diagonal (hg : g ≠ 0) (hor : orderOf g = m) (hm : 1 < m)
    (ho : Odd m) (hq : q ≠ 2) {s : ℤ} (hdiag : quadraticChar (ZMod q) 2 = s)
    (hs : ∀ k : ℕ, ¬m ∣ k → quadraticChar (ZMod q) (1 + g ^ k) = s) :
    2 * m ^ 2 + 1 ≤ q := by
  apply constant_sign hg hor hm ho hq s
  intro k
  by_cases hk : m ∣ k
  · rw [← hor, orderOf_dvd_iff_pow_eq_one] at hk
    rw [hk, one_add_one_eq_two, hdiag]
  · exact hs k hk

end Prime

end LucasSubgroupPolynomial

#print axioms LucasSubgroupPolynomial.sum_powers
#print axioms LucasSubgroupPolynomial.constant_sign
#print axioms LucasSubgroupPolynomial.split_diagonal
