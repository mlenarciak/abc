import PellLucasSymbols
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
Prime divisors of odd-index Pell coefficients. The order calculation
is in the algebraic closure of the residue field and covers both
Frobenius actions. See Note 83 for the quartic field interpretation.
-/

namespace PellLucasSymbols

variable (u : ℕ)

def tracePart (h : ℕ) : ℕ := (X u h).toNat

@[simp, norm_cast] theorem tracePart_cast (h : ℕ) :
    (tracePart u h : ℤ) = X u h := Int.toNat_of_nonneg (coeff_nonneg u h).1

theorem norm_odd {h : ℕ} (hh : Odd h) :
    tracePart u h ^ 2 + 1 = (u ^ 2 + 1) * S u h ^ 2 := by
  have hn := norm_identity u h
  rw [hh.neg_one_pow] at hn
  zify
  linarith

theorem composition {h : ℕ} (hh : Odd h) (m : ℕ) :
    X u (h * m) = X (tracePart u h) m ∧
    Y u (h * m) = Y u h * Y (tracePart u h) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, X_add, Y_add, ih.1, ih.2, X_succ, Y_succ, tracePart_cast]
    have hn := norm_identity u h
    rw [hh.neg_one_pow] at hn
    constructor
    · linear_combination -Y (tracePart u h) m * hn
    · ring

theorem S_composition {h : ℕ} (hh : Odd h) (m : ℕ) :
    S u (h * m) = S u h * S (tracePart u h) m := by
  zify
  exact (composition u hh m).2

theorem one_mod_four {q n : ℕ} (hq : q.Prime) (hn : Odd n) (hd : q ∣ S u n) :
    q % 4 = 1 := by
  have hqo := (S_odd u hn).of_dvd_nat hd
  letI : Fact q.Prime := ⟨hq⟩
  have h : q ∣ tracePart u n ^ 2 + 1 := by
    rw [norm_odd u hn]
    exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hx
  have hs : IsSquare (-1 : ZMod q) :=
    (isSquare_iff_exists_sq _).mpr ⟨tracePart u n, (eq_neg_of_add_eq_zero_left hx).symm⟩
  have := ZMod.exists_sq_eq_neg_one_iff.mp hs
  have := Nat.odd_iff.mp hqo
  omega

theorem S_index_mod {n g : ℕ} (hg : g ∣ u ^ 2 + 1) (hn : 0 < n) :
    S u n ≡ n * u ^ (n - 1) [MOD g] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h := (coeff_mod u hg k).2
  rw [← S_cast, Int.cast_natCast] at h
  simpa using h

private theorem rise {R : Type*} [CommRing R] (x : R) (n : ℕ)
    (hx : x = (u : R)) (hn : (x ^ 2 + 1) ^ 2 = 0) (hu : IsUnit x) :
    x ^ 2 * (X u n : R) = x ^ n * (x ^ 2 + (n.choose 2 : R) * (x ^ 2 + 1)) ∧
    x ^ 3 * (Y u n : R) = x ^ n * (n * x ^ 2 + (n.choose 3 : R) * (x ^ 2 + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [X_succ, Y_succ, Nat.choose_succ_succ n 1, Nat.choose_succ_succ n 2, show n.choose 1 = n by simp]
    push_cast
    rw [← hx, pow_succ x n]
    constructor
    · apply hu.mul_right_inj.mp
      linear_combination x ^ 2 * ih.1 + (x ^ 2 + 1) * ih.2 +
        (n.choose 3 : R) * x ^ n * hn
    · linear_combination x * ih.1 + x * ih.2

private theorem index_mod_four {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ u ^ 2 + 1) :
    p % 4 = 1 := by
  apply one_mod_four u hp ho
  exact ((S_index_mod u hd hp.pos).dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)

/-- For every odd p | u²+1, the coefficient S_p is p mod p². -/
theorem prime_index_congruence {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ u ^ 2 + 1) :
    S u p ≡ p [MOD p ^ 2] := by
  let R := ZMod (p ^ 2)
  let x := (u : R)
  have he : x ^ 2 + 1 = ((u ^ 2 + 1 : ℕ) : R) := by simp [x]
  have hn : (x ^ 2 + 1) ^ 2 = 0 := by
    rw [he, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd hd 2)
  have hu : IsUnit x := by
    apply IsUnit.of_mul_eq_one (-x * (1 + (x ^ 2 + 1)))
    linear_combination -hn
  have hp4 := index_mod_four u hp ho hd
  have hc : p ∣ p.choose 3 := hp.dvd_choose_self (by decide) (by have := hp.two_le; omega)
  have hzero : (p.choose 3 : R) * (x ^ 2 + 1) = 0 := by
    rw [he, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [pow_two]; exact mul_dvd_mul hc hd)
  have ht := (rise u x p rfl hn hu).2
  rw [hzero, add_zero, ← S_cast, Int.cast_natCast] at ht
  have hferm : x ^ (p - 1) * p = (p : R) := by
    letI : Fact p.Prime := ⟨hp⟩
    have hu0 : (u : ZMod p) ≠ 0 := by
      intro h
      have hpu := (ZMod.natCast_eq_zero_iff _ _).mp h
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpu (by decide : 2 ≠ 0))).mpr hd)
    have hcon : u ^ (p - 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by rw [Nat.cast_pow, Nat.cast_one, ZMod.pow_card_sub_one_eq_one hu0])
    have h := hcon.mul_right' p
    rw [one_mul, ← pow_two] at h
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  apply (hu.pow 3).mul_right_inj.mp
  rw [ht]
  calc
    _ = x ^ 3 * (x ^ (p - 1) * p) := by
      nth_rw 1 [← pow_sub_one_mul hp.ne_zero x]
      ring
    _ = _ := by rw [hferm]

/-- For an odd prime dividing the radicand the prime-index
coefficient contains exactly one copy of that prime. -/
theorem valuation_one {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ u ^ 2 + 1) :
    p ∣ S u p ∧ ¬ p ^ 2 ∣ S u p := by
  have he := prime_index_congruence u hp ho hd
  refine ⟨(he.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr (dvd_refl _), ?_⟩
  intro h
  have hh := Nat.le_of_dvd hp.pos ((he.dvd_iff (dvd_refl _)).mp h)
  have := hp.two_le
  nlinarith

theorem prime_index_nonsquare {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ u ^ 2 + 1) :
    ¬ IsSquare (S u p) := by
  obtain ⟨h, h'⟩ := valuation_one u hp ho hd
  rintro ⟨z, he⟩
  rw [he] at h h'
  have hz : p ∣ z := (hp.dvd_mul.mp h).elim id id
  exact h' (by rw [pow_two]; exact mul_dvd_mul hz hz)

theorem eval_coeff {F : Type*} [Field F] {w : F}
    (hw : w ^ 2 = (u : F) ^ 2 + 1) (k : ℕ) :
    ((u : F) + w) ^ k = (X u k : F) + (Y u k : F) * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, X_succ, Y_succ]
    push_cast
    linear_combination (Y u k : F) * hw

theorem rank_iff {q : ℕ} (qo : Odd q) {F : Type*} [Field F] [CharP F q]
    {w : F} (hw : w ^ 2 = (u : F) ^ 2 + 1) (hw0 : w ≠ 0)
    (hb : (u : F) - w ≠ 0) (k : ℕ) :
    orderOf (((u : F) + w) / (u - w)) ∣ k ↔ q ∣ S u k := by
  have hn : (-w) ^ 2 = (u : F) ^ 2 + 1 := by rw [neg_sq, hw]
  have h2 : (2 : F) ≠ 0 := by
    have hh : ¬ q ∣ 2 := fun hd => by
      have hd' := Nat.le_of_dvd (by decide : 0 < 2) hd
      have := Nat.odd_iff.mp qo
      have hq : q ≠ 1 := by
        intro h
        have h1 := CharP.cast_eq_zero F q
        simp [h] at h1
      omega
    exact_mod_cast mt (CharP.cast_eq_zero_iff F q 2).mp hh
  rw [orderOf_dvd_iff_pow_eq_one, div_pow, div_eq_one_iff_eq (pow_ne_zero k hb),
    sub_eq_add_neg, eval_coeff u hw, eval_coeff u hn,
    ← CharP.cast_eq_zero_iff F q, ← Int.cast_natCast (R := F), S_cast]
  constructor
  · intro h
    have hmul : (Y u k : F) * (2 * w) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero h2 hw0)
  · intro h
    rw [h, zero_mul, zero_mul]

private theorem frobenius_rank {q : ℕ} [Fact q.Prime] {F : Type*} [Field F] [CharP F q]
    {w : F} (hw : w ^ 2 = (u : F) ^ 2 + 1) (ha : (u : F) + w ≠ 0)
    (hb : (u : F) - w ≠ 0) :
    let d := orderOf (((u : F) + w) / (u - w))
    d ∣ q - 1 ∨ d ∣ q + 1 := by
  have hu : (u : F) ^ q = u := by rw [← frobenius_def, map_natCast]
  have hc : (w ^ q) ^ 2 = w ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hw, add_pow_char, one_pow, ← pow_mul,
      mul_comm 2 q, pow_mul, hu]
  dsimp only
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with he | he
  · left
    rw [orderOf_dvd_iff_pow_eq_one]
    apply mul_right_cancel₀ (div_ne_zero ha hb)
    rw [pow_sub_one_mul (Fact.out : Nat.Prime q).ne_zero, div_pow, add_pow_char, sub_pow_char,
      hu, he, one_mul]
  · right
    rw [orderOf_dvd_iff_pow_eq_one, pow_succ, div_pow, add_pow_char, sub_pow_char, hu, he,
      ← sub_eq_add_neg, sub_neg_eq_add, div_mul_div_comm, mul_comm]
    exact div_self (mul_ne_zero ha hb)

/-- There is one common rank at q for the entire sequence, on either
side of q according to the action of Frobenius. -/
theorem rank_at_prime {q : ℕ} (hq : q.Prime) (qo : Odd q) (hd : ¬q ∣ u ^ 2 + 1) :
    ∃ d : ℕ, (d ∣ q - 1 ∨ d ∣ q + 1) ∧ (∀ k : ℕ, d ∣ k ↔ q ∣ S u k) := by
  letI : Fact q.Prime := ⟨hq⟩
  let F := AlgebraicClosure (ZMod q)
  letI : CharP F q := (Algebra.charP_iff (ZMod q) F q).mp inferInstance
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((u : F) ^ 2 + 1) (by decide : 0 < 2)
  have hw0 : w ≠ 0 := by
    intro hz
    apply hd
    rw [← CharP.cast_eq_zero_iff F q]
    push_cast
    rw [← hw, hz, zero_pow (by decide : 2 ≠ 0)]
  have he : ((u : F) + w) * (u - w) = -1 := by linear_combination -hw
  have hne : ((u : F) + w) * (u - w) ≠ 0 := by rw [he]; exact neg_ne_zero.mpr one_ne_zero
  have ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
  exact ⟨_, frobenius_rank u hw ha hb, rank_iff u qo hw hw0 hb⟩

theorem full_power {d p h a : ℕ} (hp : p.Prime) (hd : d ∣ h * p)
    (hnd : ¬d ∣ h) (ha : p ^ a ∣ h * p) : p ^ a ∣ d := by
  obtain ⟨k, hk⟩ := hd
  have hc : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨r, hr⟩
    apply hnd
    refine ⟨r, Nat.eq_of_mul_eq_mul_right hp.pos ?_⟩
    rw [hk, hr]
    ring
  rw [hk] at ha
  exact (hc.pow_left a).dvd_of_dvd_mul_right ha

/-- A new divisor at the last p-step sees the full p-part of the
index in its Frobenius group. -/
theorem rank_last_step {q p h a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : Odd (h * p)) (ha : p ^ a ∣ h * p)
    (hd : q ∣ S u (h * p)) (he : ¬q ∣ (u ^ 2 + 1) * S u h ^ 2) :
    q % 4 = 1 ∧ (p ^ a ∣ q - 1 ∨ p ^ a ∣ q + 1) := by
  have hq0 : ¬q ∣ u ^ 2 + 1 := fun hh => he (dvd_mul_of_dvd_left hh _)
  have hq1 : ¬q ∣ S u h := fun hh => he (dvd_mul_of_dvd_right
    (dvd_pow hh (by decide : 2 ≠ 0)) _)
  obtain ⟨d, hside, hr⟩ := rank_at_prime u hq ((S_odd u hn).of_dvd_nat hd) hq0
  have hpow := full_power hp ((hr _).mpr hd) (mt (hr _).mp hq1) ha
  exact ⟨one_mod_four u hq hn hd, hside.imp (dvd_trans hpow) (dvd_trans hpow)⟩

theorem lower_bound {q P : ℕ} (hq : q.Prime) (h4 : q % 4 = 1) (ho : Odd P)
    (hside : P ∣ q - 1 ∨ P ∣ q + 1) :
    (4 * P + 1 ≤ q ∨ q = 2 * P - 1) := by
  have hq2 := hq.two_le
  have hc := Nat.coprime_two_left.mpr ho
  have h22 : Nat.Coprime 4 P := by simpa using hc.pow_left 2
  rcases hside with hm | hp
  · have hdiv := h22.mul_dvd_of_dvd_of_dvd (show 4 ∣ q - 1 by omega) hm
    have := Nat.le_of_dvd (show 0 < q - 1 by omega) hdiv
    omega
  · obtain ⟨k, hk⟩ := hc.mul_dvd_of_dvd_of_dvd (show 2 ∣ q + 1 by omega) hp
    have hp0 := ho.pos
    rcases k with _ | _ | k
    · simp at hk
    · simp only [zero_add, mul_one] at hk
      omega
    · change q + 1 = 2 * P * (k + 2) at hk
      have h := Nat.mul_le_mul_left (2 * P) (show 2 ≤ k + 2 by omega)
      omega

/-- Divisors of the last quotient other than p are exterior to the
entire earlier layer. -/
theorem last_step_away {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hd : q ∣ S u p) : ¬q ∣ u ^ 2 + 1 := by
  intro h
  have hx := ((S_index_mod u h hp.pos).dvd_iff (dvd_refl q)).mp hd
  have hqu : q ∣ u := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hx).resolve_left
    (fun hqp => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)))
  have hq2 := dvd_pow hqu (by decide : 2 ≠ 0)
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hq2).mpr h)

/-- The last quotient supplies an odd-valuation exterior prime with
the complete index p-part. The stronger lower bound below needs
a product argument over the primes of the quotient. -/
theorem exterior_last_step {p a h : ℕ} (hp : p.Prime) (ho : Odd p) (hh : Odd h)
    (hd : p ∣ u ^ 2 + 1) (ha : p ^ a ∣ h * p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ S u (h * p) ∧ Odd ((S u (h * p)).factorization q) ∧
      ¬q ∣ (u ^ 2 + 1) * S u h ^ 2 ∧ q % 4 = 1 ∧
      (p ^ a ∣ q - 1 ∨ p ^ a ∣ q + 1) ∧ (4 * p ^ a + 1 ≤ q ∨ q = 2 * p ^ a - 1) := by
  have hm : p ∣ tracePart u h ^ 2 + 1 := by
    rw [norm_odd u hh]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨q, hq, hqH, hqe, hv⟩ := exterior_prime _ ho (prime_index_nonsquare _ hp ho hm)
  rw [norm_odd u hh] at hqe
  have hqY : ¬q ∣ S u h :=
    fun hy => hqe (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) _)
  have hn := hh.mul ho
  have hqS : q ∣ S u (h * p) := by
    rw [S_composition u hh]
    exact dvd_mul_of_dvd_right hqH _
  obtain ⟨h4, hside⟩ := rank_last_step u hp hq hn ha hqS hqe
  refine ⟨q, hq, hqS, ?_, hqe, h4, hside, lower_bound hq h4 ho.pow hside⟩
  rw [S_composition u hh, Nat.factorization_mul (S_odd u hh).pos.ne'
    (S_odd (tracePart u h) ho).pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hqY, zero_add]
  exact hv

theorem quotient_one {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ u ^ 2 + 1)
    {w : ℕ} (hw : S u p = p * w) : (w : ZMod p) = 1 := by
  have he := prime_index_congruence u hp ho hd
  rw [hw, pow_two] at he
  have he' : p * w ≡ p * 1 [MOD p * p] := by simpa using he
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.mul_left_cancel' hp.ne_zero he')

theorem side_sign {p q P : ℕ} (hq : q.Prime) (hP : p ∣ P)
    (hs : P ∣ q - 1 ∨ P ∣ q + 1) :
    (q : ZMod p) = 1 ∨ (q : ZMod p) = -1 := by
  rcases hs with hs | hs
  · have hm := (Nat.modEq_iff_dvd' hq.one_lt.le).mpr (hP.trans hs)
    left
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm
  · have hm := (ZMod.natCast_eq_zero_iff _ _).mpr (hP.trans hs)
    push_cast at hm
    exact Or.inr (eq_neg_of_add_eq_zero_left hm)

/-- In a product equal to one mod p, a negative sign at odd multiplicity
needs a second such prime. -/
theorem second_negative {p w q : ℕ} (hp : p.Prime) (ho : Odd p) (hw : w ≠ 0)
    (hw1 : (w : ZMod p) = 1)
    (hall : ∀ r ∈ w.primeFactors, (r : ZMod p) = 1 ∨ (r : ZMod p) = -1)
    (hq : q ∈ w.primeFactors) (hv : Odd (w.factorization q)) (hs : (q : ZMod p) = -1) :
    ∃ r ∈ w.primeFactors, r ≠ q ∧ (r : ZMod p) = -1 ∧ Odd (w.factorization r) := by
  by_contra! h
  have hprod : (w : ZMod p) = ∏ r ∈ w.primeFactors, (r : ZMod p) ^ w.factorization r := by
    have he := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.prod_primeFactors_pow_factorization hw)
    simpa only [Nat.cast_prod, Nat.cast_pow] using he
  rw [Finset.prod_eq_single_of_mem q hq] at hprod
  · rw [hs, hv.neg_one_pow, hw1] at hprod
    have h2 : (2 : ZMod p) = 0 := by linear_combination hprod
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := hp.two_le
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := Nat.odd_iff.mp ho
    omega
  · intro r hr hrq
    rcases hall r hr with hh | hh
    · rw [hh, one_pow]
    · have hnot := h r hr hrq hh
      have hev := Nat.not_odd_iff_even.mp hnot
      rw [hh, hev.neg_one_pow]

/-- For every odd multiple n of a prime p dividing u²+1,
there is an odd-valuation divisor of S u n outside the radicand and
the preceding p-layer, of size at least 4 times the p-part of n plus 1. -/
theorem large_exterior_prime {p n : ℕ} (hp : p.Prime) (hn : Odd n)
    (hd : p ∣ u ^ 2 + 1) (hpn : p ∣ n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ S u n ∧ Odd ((S u n).factorization q) ∧
      ¬q ∣ (u ^ 2 + 1) * S u (n / p) ^ 2 ∧ q % 4 = 1 ∧
      (p ^ n.factorization p ∣ q - 1 ∨ p ^ n.factorization p ∣ q + 1) ∧
      4 * p ^ n.factorization p + 1 ≤ q := by
  let h := n / p
  let a := n.factorization p
  let P := p ^ a
  let v := tracePart u h
  have he : h * p = n := Nat.div_mul_cancel hpn
  have ho : Odd p := hn.of_dvd_nat hpn
  have hh : Odd h := (Nat.odd_mul.mp (he.symm ▸ hn : Odd (h * p))).1
  have hm : p ∣ v ^ 2 + 1 := by
    unfold v
    rw [norm_odd u hh]
    exact dvd_mul_of_dvd_left hd _
  have hP : p ∣ P := by
    have hpos : 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn.pos.ne').mp (by rwa [pow_one])
    exact dvd_pow_self p (Nat.ne_of_gt hpos)
  have ha : p ^ a ∣ h * p := he.symm ▸ Nat.ordProj_dvd n p
  obtain ⟨hw, hw2⟩ := valuation_one v hp ho hm
  obtain ⟨w, hw⟩ := hw
  have hw0 : w ≠ 0 := by
    intro hz
    have := (S_odd v ho).pos
    simp [hw, hz] at this
  have hpw : ¬p ∣ w := by
    intro hdw
    apply hw2
    rw [hw, pow_two]
    exact mul_dvd_mul (dvd_refl _) hdw
  have hsplit : S u n = S u h * (p * w) := by
    calc
      S u n = S u (h * p) := by rw [he]
      _ = _ := by rw [S_composition u hh, show S (tracePart u h) p = _ from hw]
  have hdata : ∀ q ∈ w.primeFactors,
      q ∣ S u n ∧ (S u n).factorization q = w.factorization q ∧
      ¬q ∣ (u ^ 2 + 1) * S u h ^ 2 ∧ q % 4 = 1 ∧
      (P ∣ q - 1 ∨ P ∣ q + 1) := by
    intro q hq
    obtain ⟨hqP, hqw, _⟩ := Nat.mem_primeFactors.mp hq
    have hne : q ≠ p := fun hqp => hpw (hqp ▸ hqw)
    have hqp : ¬q ∣ p := fun e => hne ((Nat.prime_dvd_prime_iff_eq hqP hp).mp e)
    have hqv : q ∣ S v p := hw.symm ▸ dvd_mul_of_dvd_right hqw p
    have hqe := last_step_away v hp hqP hne hqv
    unfold v at hqe
    rw [norm_odd u hh] at hqe
    have hqy : ¬ q ∣ S u h :=
      fun hy => hqe (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) _)
    have hqn : q ∣ S u n := by
      rw [hsplit]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqw _) _
    refine ⟨hqn, ?_, hqe, rank_last_step u hp hqP (hh.mul ho) ha (he.symm ▸ hqn) hqe⟩
    rw [hsplit, Nat.factorization_mul (S_odd u hh).pos.ne' (Nat.mul_ne_zero hp.ne_zero hw0),
      Nat.factorization_mul hp.ne_zero hw0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqy, Nat.factorization_eq_zero_of_not_dvd hqp,
      zero_add, zero_add]
  have hall : ∀ q ∈ w.primeFactors, (q : ZMod p) = 1 ∨ (q : ZMod p) = -1 :=
    fun q hq => side_sign (Nat.prime_of_mem_primeFactors hq) hP (hdata q hq).2.2.2.2
  have hlarge : ∀ q ∈ w.primeFactors, Odd (w.factorization q) →
      (q = 2 * P - 1 ∧ (q : ZMod p) = -1) ∨ 4 * P + 1 ≤ q := by
    intro q hq _
    obtain ⟨_, _, _, h4, hs⟩ := hdata q hq
    rcases lower_bound (Nat.prime_of_mem_primeFactors hq) h4 (show Odd P from ho.pow) hs with h | h
    · exact Or.inr h
    have hpos : 0 < P := Nat.ordProj_pos n p
    have heq : q + 1 = 2 * P := by omega
    have he0 := (ZMod.natCast_eq_zero_iff (q+1) p).mpr (heq.symm ▸ dvd_mul_of_dvd_right hP 2)
    push_cast at he0
    exact Or.inl ⟨h, eq_neg_of_add_eq_zero_left he0⟩
  have hns : ¬ IsSquare w := by
    intro hs
    apply not_square_mul v ho hp.prime.not_isSquare (fun _ _ h => h.trans hm) ho
    obtain ⟨z, hz⟩ := hs
    refine ⟨p * z, ?_⟩
    rw [hw, hz]
    ring
  obtain ⟨q, hqq, hqw, hqv⟩ := odd_valuation_of_nonsquare hw0 hns
  have hqm := Nat.mem_primeFactors.mpr ⟨hqq, hqw, hw0⟩
  suffices hhq : ∃ r ∈ w.primeFactors, Odd (w.factorization r) ∧ 4 * P + 1 ≤ r by
    obtain ⟨r, hr, hvr, hl⟩ := hhq
    obtain ⟨hrd, hrf, hre, hr4, hrs⟩ := hdata r hr
    exact ⟨r, Nat.prime_of_mem_primeFactors hr, hrd, hrf.symm ▸ hvr, hre, hr4, hrs, hl⟩
  rcases hlarge q hqm hqv with ⟨hqq', hqs⟩ | hl
  · obtain ⟨r, hr, hrq, _, hrv⟩ :=
      second_negative hp ho hw0 (quotient_one v hp ho hm hw) hall hqm hqv hqs
    exact ⟨r, hr, hrv, (hlarge r hr hrv).resolve_left (fun h => hrq (h.1.trans hqq'.symm))⟩
  · exact ⟨q, hqm, hqv, hl⟩

end PellLucasSymbols

#print axioms PellLucasSymbols.prime_index_congruence
#print axioms PellLucasSymbols.rank_at_prime
#print axioms PellLucasSymbols.exterior_last_step
#print axioms PellLucasSymbols.large_exterior_prime
