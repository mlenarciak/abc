import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
Jacobi symbols of Pell coefficients. The coefficient of √(u²+1)
in (u + √(u²+1))^n is denoted by S u n.

The symbol descent follows the argument of Chen and Voutier,
arXiv:1401.5450, Lemmas 2.9 and 2.10. See Note 83 for the quartic
field application. No assertion about a number field is assumed here.
-/

open scoped NumberTheorySymbols

namespace PellLucasSymbols

def unitBase (u : ℕ) : Zsqrtd ((u : ℤ) ^ 2 + 1) := ⟨u, 1⟩

def X (u n : ℕ) : ℤ := (unitBase u ^ n).re

def Y (u n : ℕ) : ℤ := (unitBase u ^ n).im

def S (u n : ℕ) : ℕ := (Y u n).toNat

variable (u : ℕ)

@[simp] theorem X_zero : X u 0 = 1 := by simp [X]
@[simp] theorem Y_zero : Y u 0 = 0 := by simp [Y]
@[simp] theorem X_one : X u 1 = u := by simp [X, unitBase]
@[simp] theorem Y_one : Y u 1 = 1 := by simp [Y, unitBase]
@[simp] theorem S_one : S u 1 = 1 := by simp [S]

theorem X_add (a b : ℕ) :
    X u (a + b) = X u a * X u b + ((u : ℤ) ^ 2 + 1) * Y u a * Y u b := by
  unfold X Y
  rw [pow_add, Zsqrtd.re_mul]

theorem Y_add (a b : ℕ) :
    Y u (a + b) = X u a * Y u b + Y u a * X u b := by
  unfold Y X
  rw [pow_add, Zsqrtd.im_mul]

theorem X_succ (a : ℕ) :
    X u (a + 1) = X u a * u + ((u : ℤ) ^ 2 + 1) * Y u a := by
  rw [X_add, X_one, Y_one, mul_one]

theorem Y_succ (a : ℕ) : Y u (a + 1) = X u a + Y u a * u := by
  rw [Y_add, X_one, Y_one, mul_one]

theorem Y_step (a : ℕ) : Y u (a + 2) = 2 * u * Y u (a + 1) + Y u a := by
  rw [Y_succ u (a + 1), X_succ, Y_succ]
  ring

theorem coeff_nonneg (a : ℕ) : 0 ≤ X u a ∧ 0 ≤ Y u a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [X_succ, Y_succ]
    obtain ⟨hx, hy⟩ := ih
    constructor <;> positivity

@[simp, norm_cast] theorem S_cast (a : ℕ) : (S u a : ℤ) = Y u a :=
  Int.toNat_of_nonneg (coeff_nonneg u a).2

theorem norm_identity (a : ℕ) :
    X u a ^ 2 - ((u : ℤ) ^ 2 + 1) * Y u a ^ 2 = (-1 : ℤ) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [X_succ, Y_succ, pow_succ]
    linear_combination -ih

private theorem Y_parity (k : ℕ) :
    ∃ a b : ℤ, Y u (2 * k) = 2 * a ∧ Y u (2 * k + 1) = 4 * b + 1 := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    let c : ℤ := u * Y u (2 * k + 1) + a
    have hc : Y u (2 * k + 2) = 2 * c := by
      rw [Y_step, ha]
      dsimp [c]
      ring
    refine ⟨c, u * c + b, ?_, ?_⟩
    · rwa [Nat.mul_succ]
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, Y_step u (2 * k + 1), hc, hb]
      ring

theorem S_mod_four {n : ℕ} (hn : Odd n) : S u n % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨_, b, _, hb⟩ := Y_parity u k
  have hc := S_cast u (2 * k + 1)
  omega

theorem S_odd {n : ℕ} (hn : Odd n) : Odd (S u n) :=
  Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one (S_mod_four u hn))

private theorem step_odd (r s : ℕ) (hs : Odd s) :
    Y u (r + s + s) + Y u r = 2 * X u (r + s) * Y u s := by
  have h := norm_identity u s
  rw [hs.neg_one_pow] at h
  rw [Y_add u (r+s), X_add, Y_add]
  linear_combination Y u r * h

private theorem step_even (r s : ℕ) (hs : Even s) :
    Y u (r + s + s) + Y u r = 2 * X u s * Y u (r + s) := by
  have h := norm_identity u s
  rw [hs.neg_one_pow] at h
  rw [Y_add u (r+s), X_add, Y_add]
  linear_combination -Y u r * h

private theorem reflect {m n r : ℕ} (hn : Odd n)
    (h : Y u n ∣ Y u m + Y u r) :
    J(S u m | S u n) = J(S u r | S u n) := by
  have hmod : (S u m : ℤ) ≡ -(S u r : ℤ) [ZMOD (S u n : ℤ)] := by
    rw [Int.modEq_iff_dvd, S_cast, S_cast, S_cast, ← neg_add', add_comm, dvd_neg]
    exact h
  rw [jacobiSym.mod_left' hmod, jacobiSym.neg _ (S_odd u hn),
    ZMod.χ₄_nat_one_mod_four (S_mod_four u hn), one_mul]

private theorem decrease {m n : ℕ} (hm : Odd m) (hn : Odd n) (h : n < m)
    (hc : m.Coprime n) :
    ∃ r, r < m ∧ Odd r ∧ r.Coprime n ∧ J(S u m | S u n) = J(S u r | S u n) := by
  have hm' := Nat.odd_iff.mp hm
  have hn' := Nat.odd_iff.mp hn
  by_cases hmn : 2 * n ≤ m
  · let r := m - 2 * n
    have e : m = r + n + n := by omega
    refine ⟨r, by omega, Nat.odd_iff.mpr (by omega), ?_, reflect u hn ?_⟩
    · exact (Nat.coprime_add_mul_right_left r n 2).mp (by rwa [show r + 2 * n = m by omega])
    · rw [e, step_odd u r n hn]
      exact dvd_mul_left _ _
  · let s := m - n
    let r := n - s
    have es : Even s := Nat.even_iff.mpr (by omega)
    have hs : s.Coprime n := (Nat.coprime_sub_self_left h.le).mpr hc
    refine ⟨r, by omega, Nat.odd_iff.mpr (by omega), ?_, reflect u hn ?_⟩
    · exact (Nat.coprime_self_sub_left (show s ≤ n by omega)).mpr hs
    · rw [show m = r + s + s by omega, step_even u r s es, show r + s = n by omega]
      exact dvd_mul_left _ _

/-- Jacobi reciprocity for the Pell coefficients at coprime odd indices. -/
theorem symbol_one {m n : ℕ} (hm : Odd m) (hn : Odd n) (hc : m.Coprime n) :
    J(S u m | S u n) = 1 := by
  induction h : m + n using Nat.strong_induction_on generalizing m n with
  | h k ih =>
    rcases lt_trichotomy n m with hlt | heq | hgt
    · obtain ⟨r, hr, ho, hp, hj⟩ := decrease u hm hn hlt hc
      rw [hj]
      exact ih (r + n) (by omega) ho hn hp rfl
    · subst n
      have := (Nat.coprime_self m).mp hc
      simp [this]
    · obtain ⟨r, hr, ho, hp, hj⟩ := decrease u hn hm hgt hc.symm
      rw [jacobiSym.quadratic_reciprocity_one_mod_four (S_mod_four u hm) (S_odd u hn), hj]
      exact ih (r + m) (by omega) ho hm hp rfl

theorem coeff_mod {g : ℕ} (hg : g ∣ u ^ 2 + 1) (k : ℕ) :
    (X u k : ZMod g) = (u : ZMod g) ^ k ∧
    (Y u (k + 1) : ZMod g) = (k + 1 : ZMod g) * (u : ZMod g) ^ k := by
  have h : (u : ZMod g) ^ 2 + 1 = 0 := by
    have hd : (g : ℤ) ∣ (u : ℤ) ^ 2 + 1 := by exact_mod_cast hg
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : (X u (k + 1) : ZMod g) = (u : ZMod g) ^ (k + 1) := by
      rw [X_succ]
      push_cast
      rw [h, zero_mul, add_zero, ih.1, pow_succ]
    refine ⟨hx, ?_⟩
    rw [Y_succ u (k + 1)]
    push_cast
    rw [hx, ih.2, pow_succ]
    ring

private theorem u_coprime {g : ℕ} (hg : g ∣ u ^ 2 + 1) : u.Coprime g := by
  apply Nat.Coprime.of_dvd_right hg
  apply Nat.Coprime.of_dvd_left (dvd_pow_self u (by decide : 2 ≠ 0))
  simp [Nat.coprime_self_add_right]

private theorem symbol_base {g r : ℕ} (hg : g ∣ u ^ 2 + 1) (hr : Odd r) :
    J(S u r | g) = J(r | g) := by
  obtain ⟨k, rfl⟩ := hr
  have hc : ((S u (2 * k + 1) : ℤ) : ZMod g) =
      (((2 * k + 1 : ℕ) : ℤ) * (u : ℤ) ^ (2 * k) : ℤ) := by
    rw [S_cast, (coeff_mod u hg (2*k)).2]
    push_cast
    rfl
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp hc
  have hu : (u : ℤ).gcd g = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact u_coprime u hg
  rw [jacobiSym.mod_left' h, jacobiSym.mul_left, jacobiSym.pow_left, pow_mul,
    jacobiSym.sq_one hu, one_pow, mul_one]

/-- At odd indices the whole supported Jacobi symbol reduces to the index. -/
theorem symbol_supported {g r : ℕ}
    (hg : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ u ^ 2 + 1) (hr : Odd r) :
    J(S u r | g) = J(r | g) := by
  by_cases h : g = 0
  · simp [h]
  have hprod := Nat.prod_primeFactorsList h
  have hn : ∀ p ∈ g.primeFactorsList, p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  conv_lhs => rhs; rw [← hprod]
  conv_rhs => rhs; rw [← hprod]
  rw [jacobiSym.list_prod_right hn, jacobiSym.list_prod_right hn]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact symbol_base u (hg p (Nat.prime_of_mem_primeFactorsList hp)
    (Nat.dvd_of_mem_primeFactorsList hp)) hr

theorem odd_valuation_of_nonsquare {g : ℕ} (hg : g ≠ 0) (hn : ¬ IsSquare g) :
    ∃ p : ℕ, p.Prime ∧ p ∣ g ∧ Odd (g.factorization p) := by
  by_contra! h
  apply hn
  rw [isSquare_iff_exists_sq]
  refine ⟨∏ p ∈ g.primeFactors, p ^ (g.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    g = ∏ p ∈ g.primeFactors, p ^ g.factorization p :=
      Nat.prod_primeFactors_pow_factorization hg
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hh := h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_mul]
      congr 1
      simp only [Nat.odd_iff] at hh
      omega

private theorem residue_sign {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ a : ℕ, J(a | p) = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; have := Nat.odd_iff.mp ho; omega)
  refine ⟨a.val, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simpa [legendreSym] using ha

/-- A CRT witness avoiding the prescribed odd index. -/
theorem witness {g n : ℕ} (hg : Odd g) (hs : ¬ IsSquare g) (hn : Odd n) :
    ∃ r : ℕ, Odd r ∧ r.Coprime n ∧ J(r | g) = -1 := by
  obtain ⟨p, hp, hpg, hval⟩ := odd_valuation_of_nonsquare hg.pos.ne' hs
  obtain ⟨a, ha⟩ := residue_sign hp (hg.of_dvd_nat hpg)
  let m := 2 * n
  let c := m / p ^ m.factorization p
  let d := g / p ^ g.factorization p
  have hm : m ≠ 0 := Nat.mul_ne_zero (by decide) hn.pos.ne'
  have hc : p.Coprime c := Nat.coprime_ordCompl hp hm
  have hd : p.Coprime d := Nat.coprime_ordCompl hp hg.pos.ne'
  obtain ⟨r, hrp, hr⟩ := Nat.chineseRemainder (hc.mul_right hd) a 1
  have hsign : J(r | p) = -1 :=
    (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hrp)).trans ha
  have hcp : r.Coprime p := by
    by_contra h
    have hz : J(r | p) = 0 := jacobiSym.eq_zero_iff.mpr
      ⟨hp.ne_zero, by rw [Int.gcd_natCast_natCast]; exact h⟩
    omega
  have hcc : r.Coprime c := by
    have h := (hr.of_dvd (dvd_mul_right c d)).gcd_eq
    simpa [Nat.Coprime] using h
  have hcm : r.Coprime (2 * n) := by
    change r.Coprime m
    have h := (hcp.pow_right (m.factorization p)).mul_right hcc
    rw [show p ^ m.factorization p * c = m from Nat.ordProj_mul_ordCompl_eq_self m p] at h
    exact h
  obtain ⟨hr2, hrn⟩ := Nat.coprime_mul_iff_right.mp hcm
  refine ⟨r, Nat.coprime_two_left.mp hr2.symm, hrn, ?_⟩
  have he : J(r | d) = 1 := by
    have hrd := hr.of_dvd (dvd_mul_left d c)
    rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hrd), Nat.cast_one, jacobiSym.one_left]
  have hfactor : g = p ^ g.factorization p * d := (Nat.ordProj_mul_ordCompl_eq_self g p).symm
  conv_lhs => rhs; rw [hfactor]
  rw [jacobiSym.mul_right' _ (Nat.ordProj_pos g p).ne' (Nat.ordCompl_pos p hg.pos.ne').ne',
    jacobiSym.pow_right, hsign, hval.neg_one_pow, he, mul_one]

/-- An odd nonsquare supported on primes dividing u²+1 cannot turn an
odd-index Pell coefficient into a square. -/
theorem not_square_mul {g n : ℕ} (hg : Odd g) (hs : ¬ IsSquare g)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ u ^ 2 + 1) (hn : Odd n) :
    ¬ IsSquare (g * S u n) := by
  obtain ⟨r, hr, hc, hsign⟩ := witness hg hs hn
  have hval : J(((g * S u n : ℕ) : ℤ) | S u r) = -1 := by
    rw [Nat.cast_mul, jacobiSym.mul_left, symbol_one u hn hr hc.symm, mul_one,
      jacobiSym.quadratic_reciprocity_one_mod_four' hg (S_mod_four u hr),
      symbol_supported u hsupp hr, hsign]
  intro h
  obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq _).mp h
  rw [ha, Nat.cast_pow, jacobiSym.pow_left] at hval
  have := sq_nonneg J(a | S u r)
  omega


/-- Exactly the square removals pass the integral-parameter arithmetic test. -/
theorem square_test_iff {g : ℕ} (hg : Odd g)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ u ^ 2 + 1) :
    (∃ n : ℕ, Odd n ∧ IsSquare (g * S u n)) ↔ IsSquare g := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact of_not_not fun hns => not_square_mul u hg hns hsupp hn h
  · intro hs
    exact ⟨1, odd_one, by simpa using hs⟩

/-- A nonsquare coefficient at an odd index has an odd-valuation prime
outside the original radicand. The nonsquare hypothesis is explicit. -/
theorem exterior_prime {n : ℕ} (hn : Odd n) (hns : ¬ IsSquare (S u n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ S u n ∧ ¬ q ∣ u ^ 2 + 1 ∧ Odd ((S u n).factorization q) := by
  obtain ⟨g, z, heq, hsf⟩ := Nat.sq_mul_squarefree (S u n)
  have hg : Odd g := (S_odd u hn).of_dvd_nat (by rw [← heq]; exact dvd_mul_left _ _)
  have hz : z ≠ 0 := by
    intro h
    have := (S_odd u hn).pos
    simp [← heq, h] at this
  have hg' : ¬ IsSquare g := by
    rintro ⟨v, hv⟩
    apply hns
    refine ⟨z * v, ?_⟩
    rw [← heq, hv]
    ring
  have hgs : IsSquare (g * S u n) := by
    refine ⟨z * g, ?_⟩
    rw [← heq]
    ring
  by_contra! h
  apply not_square_mul u hg hg' _ hn hgs
  intro p hp hpg
  by_contra hd
  have hv := h p hp (by rw [← heq]; exact dvd_mul_of_dvd_right hpg _) hd
  have hf : g.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hsf hp hpg
  rw [← heq, Nat.factorization_mul (pow_ne_zero _ hz) hg.pos.ne',
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hf] at hv
  exact hv ⟨z.factorization p, rfl⟩

end PellLucasSymbols

#print axioms PellLucasSymbols.symbol_one
#print axioms PellLucasSymbols.not_square_mul
#print axioms PellLucasSymbols.square_test_iff
#print axioms PellLucasSymbols.exterior_prime
