import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Zify

/-!
# Rational square values of 1 + 2^m + 3^n

Leitner's Theorem 3.1 gives the nonnegative cases. We prove them using
small residue certificates and include negative exponents over ℚ.
-/

namespace TwoThreeSquares

private theorem periodic {b d k : ℕ} (e : ℕ) (h : b ^ k ≡ 1 [MOD d]) :
    b ^ e ≡ b ^ (e % k) [MOD d] := by
  have he := (h.pow (e / k)).mul_left (b ^ (e % k))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at he
  exact he

private theorem zero_tail {b d k e : ℕ} (h : d ∣ b ^ k) (hle : k ≤ e) :
    b^e ≡ 0 [MOD d] := by
  exact Nat.mod_eq_zero_of_dvd (h.trans (pow_dvd_pow b hle))

private theorem square_mod {d y a : ℕ} (h : y ^ 2 = a) :
    (y % d)^2 ≡ a [MOD d] := by
  rw [← h]
  exact (Nat.mod_modEq _ _).pow _

private theorem congruence_three {m n y : ℕ} (hn : 2 ≤ n)
    (h : y^2 = 1 + 2^m + 3^n) : m % 6 = 3 := by
  have t : ∀ i : Fin 6, ∀ j : Fin 9,
      (j.val)^2 ≡ 1 + 2^i.val + 0 [MOD 9] → i.val = 3 := by
    decide +kernel
  exact t ⟨_, Nat.mod_lt m (by decide)⟩ ⟨_, Nat.mod_lt y (by decide)⟩
    ((square_mod h).trans (((periodic m (by decide : 2^6 ≡ 1 [MOD 9])).add_left 1).add
      (zero_tail (by decide : 9 ∣ 3^2) hn)))

private theorem congruence_one {m n y : ℕ} (hm : 4 ≤ m)
    (h : y^2 = 1 + 2^m + 3^n) : n % 4 = 1 := by
  have t : ∀ i : Fin 4, ∀ j : Fin 16,
      (j.val)^2 ≡ 1 + 0 + 3^i.val [MOD 16] → i.val = 1 := by
    decide +kernel
  exact t ⟨_, Nat.mod_lt n (by decide)⟩ ⟨_, Nat.mod_lt y (by decide)⟩
    ((square_mod h).trans (((zero_tail (by decide : 16 ∣ 2^4) hm).add_left 1).add
      (periodic n (by decide : 3^4 ≡ 1 [MOD 16]))))

private theorem impossible_large {m n y : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    (h : y^2 = 1 + 2^m + 3^n) : False := by
  have hm6 := congruence_three hn h
  have hn4 := congruence_one hm h
  have hm4 : m % 4 = 1 := by
    have t : ∀ i : Fin 4, ∀ j : Fin 5,
        (j.val)^2 ≡ 1 + 2^i.val + 3^1 [MOD 5] → i.val % 2 = 1 → i.val = 1 := by
      decide +kernel
    have e := (square_mod (d := 5) h).trans
      (((periodic m (by decide : 2^4 ≡ 1 [MOD 5])).add_left 1).add
      (periodic n (by decide : 3^4 ≡ 1 [MOD 5])))
    rw [hn4] at e
    exact t ⟨_, Nat.mod_lt m (by decide)⟩ ⟨_, Nat.mod_lt y (by decide)⟩ e
      (show m % 4 % 2 = 1 by omega)
  have hn3 : n % 3 ≠ 1 := by
    have hm3 : m % 3 = 0 := by omega
    have t : ∀ i : Fin 6, ∀ j : Fin 7,
        (j.val)^2 ≡ 1 + 2^0 + 3^i.val [MOD 7] → i.val % 3 ≠ 1 := by
      decide +kernel
    have e := (square_mod (d := 7) h).trans
      (((periodic m (by decide : 2^3 ≡ 1 [MOD 7])).add_left 1).add
      (periodic n (by decide : 3^6 ≡ 1 [MOD 7])))
    rw [hm3] at e
    have hh : n % 6 % 3 ≠ 1 := t ⟨_, Nat.mod_lt n (by decide)⟩
      ⟨_, Nat.mod_lt y (by decide)⟩ e
    omega
  have hm12 : m % 12 = 9 := by omega
  have t : ∀ i : Fin 3, ∀ j : Fin 13,
      (j.val)^2 ≡ 1 + 2^9 + 3^i.val [MOD 13] → i.val = 1 := by
    decide +kernel
  have e := (square_mod (d := 13) h).trans
    (((periodic m (by decide : 2^12 ≡ 1 [MOD 13])).add_left 1).add
    (periodic n (by decide : 3^3 ≡ 1 [MOD 13])))
  rw [hm12] at e
  exact hn3 (t ⟨_, Nat.mod_lt n (by decide)⟩ ⟨_, Nat.mod_lt y (by decide)⟩ e)

/-- Both factors of a difference of squares that is a prime power are
powers of the same prime. Hence the smaller divides the difference. -/
theorem prime_gap {p a n y : ℕ} (hp : Nat.Prime p) (ha : 0 < a)
    (h : y ^ 2 = a ^ 2 + p ^ n) : y ≤ 3 * a := by
  have hau : a < y := by
    have hu := pow_pos hp.pos n
    by_contra! hle
    nlinarith
  have hf : (y - a) * (y + a) = p ^ n := by
    have hc := Nat.sub_add_cancel hau.le
    nlinarith
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp
    (show y - a ∣ p ^ n from ⟨y + a, hf.symm⟩)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp
    (show y + a ∣ p ^ n from ⟨y - a, by rw [← hf, mul_comm]⟩)
  have hij : i ≤ j := by
    by_contra! he
    have ht := Nat.pow_lt_pow_right hp.one_lt he
    omega
  have hd : y - a ∣ y + a := by rw [hi, hj]; exact pow_dvd_pow p hij
  have hd' := Nat.dvd_sub hd (dvd_refl _)
  have := Nat.le_of_dvd (show 0 < y + a - (y - a) by omega) hd'
  omega

private theorem eq_of_small_gap {p a n y : ℕ} (hp : Nat.Prime p) (ha : 0 < a)
    (h : y ^ 2 = a ^ 2 + p ^ n) :
    p^n ≤ 8 * a^2 := by
  have hy := prime_gap hp ha h
  nlinarith

private theorem large_exponent {p n k : ℕ} (h : 1 < p) (hlt : p^n < p^k) :
    n < k := by
  by_contra! hle
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega) hle)) hlt

theorem nonnegative {m n y : ℕ} (h : y ^ 2 = 1 + 2^m + 3^n) :
    (m = 1 ∧ n = 0) ∨ (m = 5 ∧ n = 1) ∨ (m = 3 ∧ n = 3) := by
  rcases n with _ | (_ | n)
  · have hm : m < 2 := by
      by_contra! he
      have hh := (square_mod (d := 4) h).trans
        (((zero_tail (by decide : 4 ∣ 2^2) he).add_left 1).add_right (3^0))
      exact (by decide +kernel : ∀ t : Fin 4, ¬(t.val^2 ≡ 1+0+3^0 [MOD 4]))
        ⟨_, Nat.mod_lt y (by decide)⟩ hh
    interval_cases m
    · norm_num at h
      have : y < 2 := by nlinarith
      interval_cases y <;> norm_num at h
    · exact .inl ⟨rfl, rfl⟩
  · have hg : y^2 = 2^2 + 2^m := by rw [h]; norm_num; omega
    have hm : m < 6 := large_exponent (by decide : 1 < (2:ℕ))
      (lt_of_le_of_lt (eq_of_small_gap Nat.prime_two (by decide) hg) (by decide))
    have hy := prime_gap Nat.prime_two (by decide) hg
    have hs : ∀ i : Fin 6, ∀ j : Fin 7, j.val^2 = 2^2 + 2^i.val → i.val = 5 := by
      decide +kernel
    exact .inr (.inl ⟨hs ⟨m, hm⟩ ⟨y, by omega⟩ hg, rfl⟩)
  · have hn : 2 ≤ n + 2 := by omega
    have hm6 := congruence_three hn h
    have hm : m < 4 := by
      by_contra! he
      exact impossible_large he hn h
    have he : m = 3 := by omega
    subst m
    have hg : y^2 = 3^2 + 3^(n+2) := by simpa using h
    have hn' : n + 2 < 4 := large_exponent (by decide : 1 < (3:ℕ))
      (lt_of_le_of_lt (eq_of_small_gap Nat.prime_three (by decide) hg) (by decide))
    have hy := prime_gap Nat.prime_three (by decide) hg
    have hs : ∀ i : Fin 4, ∀ j : Fin 10, j.val^2 = 3^2 + 3^i.val → i.val = 3 := by
      decide +kernel
    exact .inr (.inr ⟨rfl, hs ⟨_, hn'⟩ ⟨y, by omega⟩ hg⟩)

private theorem coprime_split {p x u v : ℕ} (a : ℕ) (hp : Nat.Prime p)
    (hx : x = p ^ a) (hc : ¬p ∣ u ∨ ¬p ∣ v) (hd : x^2 ∣ u*v) :
    x^2 ∣ v ∨ x^2 ∣ u := by
  subst x
  rcases hc with h | h
  · exact Or.inl ((((hp.coprime_iff_not_dvd.mpr h).pow_left a).pow_left 2).dvd_of_dvd_mul_left hd)
  · exact Or.inr ((((hp.coprime_iff_not_dvd.mpr h).pow_left a).pow_left 2).dvd_of_dvd_mul_right hd)

private theorem full_factor {p x y u v : ℕ} (a : ℕ) (hp : Nat.Prime p)
    (hx : x = p^a) (hy : ¬p ∣ y) (huv : v = u + 2*y)
    (hf : u*v = x^2*(y^2+1)) :
    x^2 ∣ v ∨ x^2 ∣ u := by
  by_cases hu : p ∣ u
  · by_cases hv : p ∣ v
    · have hp2 := (hp.dvd_mul.mp ((Nat.dvd_add_iff_right hu).mpr
          (show p ∣ u + 2*y by rw [← huv]; exact hv))).resolve_right hy
      have hpe := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hp2
      have he : p = 2 := le_antisymm hpe hp.two_le
      subst p
      obtain ⟨s, rfl⟩ := hu
      obtain ⟨t, rfl⟩ := hv
      have he : 2 ∣ y^2 + 1 := by
        have hyo : y = 2 * (y / 2) + 1 := by omega
        exact ⟨2*(y/2)^2 + 2*(y/2) + 1, by
          conv_lhs => rw [hyo]
          ring⟩
      obtain ⟨c, hc⟩ := he
      have hst : x^2 ∣ s*(2*t) := by
        refine ⟨c, ?_⟩
        rw [hc] at hf
        nlinarith
      have hts : x^2 ∣ t*(2*s) := by rwa [show t*(2*s) = s*(2*t) by ring]
      rw [hx] at hst hts ⊢
      by_cases hs : 2 ∣ s
      · have ht : ¬2 ∣ t := by omega
        exact .inr ((((hp.coprime_iff_not_dvd.mpr ht).pow_left a).pow_left 2
          ).dvd_of_dvd_mul_left hts)
      · exact .inl ((((hp.coprime_iff_not_dvd.mpr hs).pow_left a).pow_left 2
          ).dvd_of_dvd_mul_left hst)
    · exact coprime_split a hp hx (.inr hv) ⟨_, hf⟩
  · exact coprime_split a hp hx (.inl hu) ⟨_, hf⟩

/-- The larger denominator alone suffices if it is a prime power. -/
theorem larger_factor {p x y z : ℕ} (a : ℕ) (hp : Nat.Prime p)
    (hx : x = p^a) (hy : ¬p ∣ y) (hlt : y < x)
    (hf : z^2 = x^2*y^2+x^2+y^2) :
    x = y+1 := by
  have hpx : 0 < x := by omega
  have hx2 : y^2 < z^2 := by
    have hu : 0 < x^2 := by positivity
    omega
  have hzy : y < z := by
    by_contra! h
    nlinarith
  have hid : (z-y)*(z+y) = x^2*(y^2+1) := by
    have he := Nat.sub_add_cancel hzy.le
    nlinarith
  have hv := full_factor (u := z-y) (v := z+y) a hp hx hy (by omega) hid
  have hle : x^2 ≤ z+y := by
    rcases hv with h | h
    · exact Nat.le_of_dvd (by omega) h
    · exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
  by_contra! hn
  have hlt' : (y+1)^2 < x^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hpos : 0 < x^2 := by positivity
  have hzero := Nat.mul_lt_mul_of_pos_left hlt' hpos
  have ht : x^2-y ≤ z := by omega
  have hu : y ≤ x^2 := by nlinarith
  have hi := Nat.sub_add_cancel hu
  have ht2 : (x^2-y)^2 ≤ z^2 := by nlinarith
  have hid' : (x^2-y)^2 + 2*x^2*y = (x^2)^2 + y^2 := by
    have hc' : (x^2-y) + y = x^2 := hi
    calc
      _ = ((x^2-y) + y)^2 + y^2 := by
        rw [show 2*x^2*y = 2*((x^2-y)+y)*y by rw [hi]]
        ring
      _ = _ := by rw [hc']
  nlinarith

private theorem parity_three (b : ℕ) :
    (3^b ≡ 1 [MOD 8] ∧ b % 2 = 0) ∨ (3^b ≡ 3 [MOD 8] ∧ b % 2 = 1) := by
  have hh := periodic b (by decide : 3^2 ≡ 1 [MOD 8])
  rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb
  · rw [hb] at hh
    exact .inl ⟨hh,hb⟩
  · rw [hb] at hh
    exact .inr ⟨by simpa using hh,hb⟩

theorem consecutive {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 2^a = 3^b+1 ∨ 3^b = 2^a+1) :
    (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by
  by_cases hs : a < 3
  · have hb' : b < 2 := by
      apply large_exponent (by decide : 1 < (3:ℕ))
      have ht := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hs
      norm_num at ht ⊢
      omega
    omega
  have he := zero_tail (by decide : 8 ∣ 2^3) (le_of_not_gt hs)
  have he2 : 2^a % 8 = 0 := he
  have h1 : 3^b = 2^a + 1 ∧ b % 2 = 0 := by
    rcases parity_three b with ⟨h3, h0⟩ | ⟨h3, h0⟩
    · have h3' : 3^b % 8 = 1 := h3
      omega
    · have h3' : 3^b % 8 = 3 := h3
      omega
  have heven : (3^(b/2))^2 = 1^2 + 2^a := by
    rw [← pow_mul, show b / 2 * 2 = b by omega, h1.1]
    omega
  have hu := prime_gap Nat.prime_two (by decide : 0 < 1) heven
  have hh : b / 2 < 2 := large_exponent (by decide : 1 < (3:ℕ)) (by omega)
  have h2 : b = 2 := by omega
  have ha3 : 2^a = 2^3 := by
    rw [h2] at h1
    omega
  exact Or.inr (.inr ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) ha3, h2⟩)

theorem reciprocal {a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hf : z^2 = (2^a)^2*(3^b)^2+(2^a)^2+(3^b)^2) :
    (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by
  have h3 : ¬2 ∣ 3^b := fun hh => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hh)
  have h2 : ¬3 ∣ 2^a := fun hh => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  apply consecutive ha hb
  rcases lt_trichotomy (2^a) (3^b) with h | h | h
  · right
    exact larger_factor b Nat.prime_three rfl h2 h (by linarith : z^2 =
      (3^b)^2*(2^a)^2+(3^b)^2+(2^a)^2)
  · exfalso
    apply h3
    rw [← h]
    exact dvd_pow_self 2 ha.ne'
  · exact Or.inl (larger_factor a Nat.prime_two rfl h3 h hf)

private theorem rational_division {u v : ℕ} (hv : 0 < v) (hc : u.Coprime v)
    (hs : IsSquare ((u:ℚ) / v)) :
    IsSquare u ∧ IsSquare v := by
  have hc' : (u:ℤ).natAbs.Coprime (v:ℤ).natAbs := by simpa using hc
  have hpos : 0 < (v:ℤ) := by exact_mod_cast hv
  obtain ⟨hu, hd⟩ := Rat.isSquare_iff.mp hs
  have hum : ((u:ℚ) / v).num = (u:ℤ) := by
    simpa using Rat.num_div_eq_of_coprime hpos hc'
  have hden : ((u:ℚ) / v).den = v := by
    have hh := Rat.den_div_eq_of_coprime hpos hc'
    apply Int.ofNat_injective
    simpa using hh
  rw [hum, Int.isSquare_natCast_iff] at hu
  rw [hden] at hd
  exact ⟨hu,hd⟩

private theorem cleared {i j : ℕ} {a c : ℕ}
    (hi : a = 1 ∨ i = 0) (hj : c = 1 ∨ j = 0)
    (hs : IsSquare (1 + (a:ℚ)/2^i + (c:ℚ)/3^j)) :
    ∃ r s z : ℕ, i = 2*r ∧ j = 2*s ∧
        z^2 = 2^i*3^j + a*3^j + c*2^i := by
  let u := 2^i*3^j + a*3^j + c*2^i
  have hc : Nat.Coprime (2^i) (3^j) :=
    ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
  have hc1 : u.Coprime (2^i) := by
    rcases hi with rfl | rfl
    · rw [show u = 3^j + 2^i*(3^j+c) by dsimp [u]; ring]
      exact (Nat.coprime_add_mul_left_left _ _ _).mpr hc.symm
    · simp
  have hc2 : u.Coprime (3^j) := by
    rcases hj with rfl | rfl
    · rw [show u = 2^i + 3^j*(2^i+a) by dsimp [u]; ring]
      exact (Nat.coprime_add_mul_left_left _ _ _).mpr hc
    · simp
  have hu : (u:ℚ) / ((2^i*3^j:ℕ):ℚ) = 1 + (a:ℚ)/2^i + (c:ℚ)/3^j := by
    dsimp [u]
    push_cast
    field_simp
  rw [← hu] at hs
  obtain ⟨⟨z, hz⟩, ⟨v, hv⟩⟩ := rational_division (by positivity) (hc1.mul_right hc2) hs
  have hval : (2^i*3^j:ℕ) = v^2 := by rw [sq]; exact hv
  have ht := congrArg Nat.factorization hval
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow, Nat.factorization_pow] at ht
  have h2 := congrArg (fun f : ℕ →₀ ℕ => f 2) ht
  have h3 := congrArg (fun f : ℕ →₀ ℕ => f 3) ht
  simp at h2 h3
  exact ⟨v.factorization 2, v.factorization 3, z, h2, h3, by rw [sq]; exact hz.symm⟩

private theorem negative_left {r n z : ℕ} (hr : 0 < r)
    (h : z^2 = 2^(2*r)+1+3^n*2^(2*r)) :
    r = 1 ∧ n = 0 := by
  by_cases hn : n = 0
  · have hg : z^2 = 1^2 + 2^(2*r+1) := by
      rw [hn] at h
      rw [pow_succ 2 (2*r)]
      simp at h
      omega
    have hu := eq_of_small_gap Nat.prime_two (by decide) hg
    have he : 2*r+1 < 4 :=
      large_exponent (by decide : 1 < (2:ℕ)) (lt_of_le_of_lt hu (by decide))
    omega
  · have h2 := (by decide : 2^2 ≡ 1 [MOD 3]).pow r
    rw [← pow_mul,one_pow] at h2
    have h3 := zero_tail (by decide : 3 ∣ 3^1) (show 1 ≤ n by omega)
    have hh := (square_mod (d := 3) h).trans ((h2.add_right 1).add (h3.mul h2))
    exact False.elim ((by decide +kernel : ∀ t : Fin 3, ¬(t.val^2 ≡ 1+1+0*1 [MOD 3]))
      ⟨_, Nat.mod_lt z (by decide)⟩ hh)

private theorem negative_right {s m z : ℕ} (hs : 0 < s)
    (h : z^2 = 3^(2*s)+2^m*3^(2*s)+1) : False := by
  have h3 := (by decide : 3^2 ≡ 1 [MOD 8]).pow s
  rw [← pow_mul,one_pow] at h3
  have hm : m = 1 := by
    have hh := (square_mod (d := 8) h).trans
      ((h3.add (h3.mul_left (2^m))).add_right 1)
    by_cases hle : m < 3
    · have htbl : ∀ i : Fin 3, ∀ j : Fin 8,
          j.val^2 ≡ 1+2^i.val*1+1 [MOD 8] → i.val = 1 := by decide +kernel
      exact htbl ⟨m,hle⟩ ⟨_,Nat.mod_lt z (by decide)⟩ hh
    · have ht := zero_tail (by decide : 8 ∣ 2^3) (le_of_not_gt hle)
      have hh' := hh.trans (((ht.mul_right 1).add_left 1).add_right 1)
      exact False.elim ((by decide +kernel : ∀ t : Fin 8, ¬(t.val^2 ≡ 1+0*1+1 [MOD 8]))
        ⟨_, Nat.mod_lt z (by decide)⟩ hh')
  have hg : z^2 = 1^2 + 3^(2*s+1) := by
    rw [hm, pow_one] at h
    rw [pow_succ 3 (2*s)]
    omega
  have hu := eq_of_small_gap Nat.prime_three (by decide) hg
  have he : 2*s+1 < 2 :=
    large_exponent (by decide : 1 < (3:ℕ)) (lt_of_le_of_lt hu (by decide))
  omega

/-- Complete list over rational square roots and signed integral exponents. -/
theorem square_iff (m n : ℤ) :
    IsSquare (1 + (2:ℚ)^m + 3^n) ↔
    (m = 1 ∧ n = 0) ∨ (m = 5 ∧ n = 1) ∨ (m = 3 ∧ n = 3) ∨
    (m = -2 ∧ n = 0) ∨ (m = -2 ∧ n = -2) ∨ (m = -4 ∧ n = -2) ∨
    (m = -6 ∧ n = -4) := by
  constructor
  · intro hs
    rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = ↑i := ⟨m.toNat,by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ↑j := ⟨n.toNat,by omega⟩
      rw [zpow_natCast,zpow_natCast] at hs
      have hh : IsSquare ((↑(1+2^i+3^j:ℕ)):ℚ) := by push_cast; exact hs
      obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp hh
      have ht := nonnegative (m := i) (n := j) (y := z) (by rw [sq]; exact hz.symm)
      omega
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = ↑i := ⟨m.toNat,by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -↑j := ⟨(-n).toNat,by omega⟩
      rw [zpow_natCast,zpow_neg,zpow_natCast] at hs
      obtain ⟨_,s,z,_,hj,hz⟩ := cleared (i := 0) (j := j) (a := 2^i) (c := 1)
        (.inr rfl) (.inl rfl) (by simpa using hs)
      subst j
      exact False.elim (negative_right (m := i) (z := z) (s := s) (by omega)
        (by simpa using hz))
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -↑i := ⟨(-m).toNat,by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ↑j := ⟨n.toNat,by omega⟩
      rw [zpow_neg,zpow_natCast,zpow_natCast] at hs
      obtain ⟨r,_,z,hi,_,hz⟩ := cleared (i := i) (j := 0) (a := 1) (c := 3^j)
        (.inl rfl) (.inr rfl) (by simpa using hs)
      subst i
      have hh := negative_left (r := r) (n := j) (z := z) (by omega) (by simpa using hz)
      omega
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -↑i := ⟨(-m).toNat,by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -↑j := ⟨(-n).toNat,by omega⟩
      rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast] at hs
      obtain ⟨r,s,z,hi,hj,hz⟩ := cleared (i := i) (j := j) (a := 1) (c := 1)
        (.inl rfl) (.inl rfl) (by simpa using hs)
      subst i
      subst j
      rw [mul_comm 2 r, mul_comm 2 s, pow_mul, pow_mul, one_mul, one_mul] at hz
      have hh := reciprocal (a := r) (b := s) (z := z) (by omega) (by omega)
        (by linarith)
      omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨2,by norm_num⟩
    · exact ⟨6,by norm_num⟩
    · exact ⟨6,by norm_num⟩
    · exact ⟨3/2,by norm_num⟩
    · exact ⟨7/6,by norm_num⟩
    · exact ⟨13/12,by norm_num⟩
    · exact ⟨73/72,by norm_num⟩

end TwoThreeSquares

#print axioms TwoThreeSquares.prime_gap
#print axioms TwoThreeSquares.nonnegative
#print axioms TwoThreeSquares.larger_factor
#print axioms TwoThreeSquares.consecutive
#print axioms TwoThreeSquares.reciprocal
#print axioms TwoThreeSquares.square_iff
