import PellLucasRank
import SplitCharacterSubgroup

/-!
A quadratic lower bound on each prime-power layer at an odd
prime p dividing u²+1. The proof uses the split character bound
on the subgroup of order p^(a+1). See Note 84.
-/

open scoped NumberTheorySymbols

namespace PellLucasSymbols

variable (u : ℕ)

private theorem fourth_power {F : Type*} [Field F] {q p : ℕ} [CharP F q]
    (hp : Odd p) (hd : q ∣ S u p) {w : F} (hw : w ^ 2 = (u : F) ^ 2 + 1) :
    ((u : F) + w) ^ (4 * p) = 1 := by
  have hy : (Y u p : F) = 0 := by
    rw [← S_cast, Int.cast_natCast, CharP.cast_eq_zero_iff F q]
    exact hd
  have he := congrArg (fun z : ℤ => (z : F)) (norm_identity u p)
  rw [hp.neg_one_pow] at he
  push_cast at he
  rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at he
  rw [mul_comm 4 p, pow_mul, eval_coeff u hw p, hy, zero_mul, add_zero,
    show (4 : ℕ) = 2 * 2 by decide, pow_mul, he]
  norm_num

/-- At a prime q of an odd-index coefficient, q ≡ 1 mod p ensures
that the quadratic algebra splits. -/
theorem split_at_one {q p : ℕ} [hq : Fact q.Prime] (hp : Odd p)
    (hd : q ∣ S u p) (hs : p ∣ q - 1) :
    ∃ w : ZMod q, w ^ 2 = (u : ZMod q) ^ 2 + 1 := by
  have hf := one_mod_four u hq.out hp hd
  have h4 : 4 ∣ q - 1 := by omega
  have hcp : Nat.Coprime 4 p := by simpa using (Nat.coprime_two_left.mpr hp).pow_left 2
  obtain ⟨k, hk⟩ := hcp.mul_dvd_of_dvd_of_dvd h4 hs
  let F := AlgebraicClosure (ZMod q)
  letI : CharP F q := (Algebra.charP_iff (ZMod q) F q).mp inferInstance
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((u : F) ^ 2 + 1) (by decide : 0 < 2)
  have he : ((u : F) + w) ^ q = (u : F) + w := by
    have := hq.out.pos
    calc
      _ = ((u : F) + w) ^ (4 * p * k + 1) := by rw [← hk, Nat.sub_add_cancel this]
      _ = _ := by rw [pow_succ, pow_mul, fourth_power u hp hd hw, one_pow, one_mul]
  have hu : (u : F) ^ q = u := by rw [← frobenius_def, map_natCast]
  rw [add_pow_char, hu] at he
  have hy : w ∈ (⊥ : Subfield F) := (Subfield.mem_bot_iff_pow_eq_self F q).mpr
    (add_left_cancel he)
  rw [← ZMod.fieldRange_castHom_eq_bot q] at hy
  obtain ⟨v, hv⟩ := hy
  refine ⟨v, (ZMod.castHom (m := q) dvd_rfl F).injective ?_⟩
  rw [map_pow, map_add, map_pow, map_natCast, map_one, hv, hw]

theorem trace_composition {h : ℕ} (hh : Odd h) (m : ℕ) :
    tracePart u (h * m) = tracePart (tracePart u h) m := by
  unfold tracePart
  rw [(composition u hh m).1]
  rfl

private theorem quotient_symbol {p q z a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : Odd p) (hN : p ∣ u ^ 2 + 1)
    (he : S (tracePart u (p ^ a)) p = p * (q * z ^ 2))
    {r : ℕ} (hr : Odd r) (hrp : ¬p ∣ r) :
    J(S u r | q) = J(r | p) := by
  have hcp := (hp.coprime_iff_not_dvd.mpr hrp).symm
  have hh := symbol_one u hr (ho.pow.mul ho) ((hcp.pow_right a).mul_right hcp)
  have he0 : p * (q * z ^ 2) ≠ 0 := he ▸ (S_odd (tracePart u (p ^ a)) ho).pos.ne'
  rw [S_composition u ho.pow, he, jacobiSym.mul_right' _ (S_odd u ho.pow).pos.ne' he0,
    symbol_one u hr ho.pow (hcp.pow_right a), one_mul] at hh
  have hz : z ≠ 0 := by
    intro h
    simp [h] at he0
  have hsup : ∀ a : ℕ, a.Prime → a ∣ p → a ∣ u ^ 2 + 1 := fun _ _ h => h.trans hN
  rw [jacobiSym.mul_right' _ hp.ne_zero (Nat.mul_ne_zero hq.ne_zero (pow_ne_zero _ hz)),
    jacobiSym.mul_right' _ hq.ne_zero (pow_ne_zero _ hz), jacobiSym.pow_right,
    symbol_supported u hsup hr] at hh
  have hr1 : (r : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hrp).symm
  have hc : J(S u r | z) ^ 2 = 1 := by
    rcases jacobiSym.trichotomy (S u r) z with h | h | h
    · rw [h] at hh
      norm_num at hh
    · rw [h, one_pow]
    · rw [h]
      norm_num
  rw [hc, mul_one] at hh
  have heq := jacobiSym.sq_one hr1
  calc
    _ = J(r | p) ^ 2 * J(S u r | q) := by rw [heq, one_mul]
    _ = _ := by rw [pow_two, mul_assoc, hh, mul_one]

private theorem odd_double_symbol {p q z a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : Odd p) (hN : p ∣ u ^ 2 + 1)
    (he : S (tracePart u (p ^ a)) p = p * (q * z ^ 2))
    {r : ℕ} (hr : Odd r) (hrp : ¬p ∣ r) :
    J(S u (2*r+p^(a+1)) | q) * J(S u r | q) = J(2 | p) := by
  have h2 := Nat.coprime_two_right.mpr ho
  have hc := (h2.mul_right (hp.coprime_iff_not_dvd.mpr hrp))
  have hdp : p ∣ p ^ (a+1) := dvd_pow_self p (Nat.succ_ne_zero _)
  have hs : ¬p ∣ 2*r+p^(a+1) := fun hd =>
    hp.coprime_iff_not_dvd.mp hc ((Nat.dvd_add_iff_left hdp).mpr hd)
  have heo : Odd (2*r+p^(a+1)) := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp (show Odd (p ^ (a+1)) from ho.pow); omega
  rw [quotient_symbol u hp hq ho hN he heo hs, quotient_symbol u hp hq ho hN he hr hrp]
  have hmod : 2*r+p^(a+1) ≡ 2*r [MOD p] := by
    simp [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdp]
  have hr1 : (r : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hrp).symm
  rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hmod), Nat.cast_mul,
    jacobiSym.mul_left, mul_assoc, ← sq, jacobiSym.sq_one hr1, mul_one]
  norm_num

private theorem residue_expression {p q : ℕ} [Fact q.Prime] {w : ZMod q}
    (hw : w ^ 2 = (u : ZMod q) ^ 2 + 1) (hw0 : w ≠ 0) (h2 : (2 : ZMod q) ≠ 0)
    (hb : (u : ZMod q) - w ≠ 0)
    (hp : (((u : ZMod q) + w) / (u - w)) ^ p = 1) (r : ℕ) :
    (S u (2*r+p) : ZMod q) =
      ((u : ZMod q) - w) ^ (r + p) * (1 + (((u : ZMod q) + w)/(u - w)) ^ r) * S u r := by
  let a := (u : ZMod q) + w
  let b := (u : ZMod q) - w
  let g := a / b
  have h (k : ℕ) : (2 * w) * S u k = b ^ k * (g ^ k - 1) := by
    have hn : (-w) ^ 2 = (u : ZMod q) ^ 2 + 1 := by rw [neg_sq, hw]
    have heq : b ^ k * g ^ k = a ^ k := by
      rw [← mul_pow, show b*g=a from mul_div_cancel₀ _ hb]
    have hcast : ((Y u k : ℤ) : ZMod q) = (S u k : ZMod q) := by
      rw [← S_cast, Int.cast_natCast]
    rw [mul_sub, heq, mul_one]
    dsimp only [a,b]
    rw [sub_eq_add_neg (u : ZMod q) w, eval_coeff u hw, eval_coeff u hn, hcast]
    ring
  change _ = b ^ (r + p) * (1 + g ^ r) * S u r
  change g ^ p = 1 at hp
  apply mul_left_cancel₀ (mul_ne_zero h2 hw0)
  rw [h, mul_left_comm (2*w) _ (S u r : ZMod q), h, pow_add, pow_add, hp,
    mul_one, pow_add, mul_comm 2 r, pow_mul, pow_mul]
  ring

private theorem char_eq_symbol {q : ℕ} [Fact q.Prime] (x : ℕ) :
    quadraticChar (ZMod q) (x : ZMod q) = J(x | q) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]

private theorem ratio_sign {p q z a : ℕ} (hp : p.Prime) [hq : Fact q.Prime]
    (ho : Odd p) (hN : p ∣ u ^ 2 + 1)
    (he : S (tracePart u (p ^ a)) p = p * (q * z ^ 2))
    {w : ZMod q} (hw : w ^ 2 = (u : ZMod q) ^ 2 + 1) (hw0 : w ≠ 0) (h2 : (2 : ZMod q) ≠ 0)
    (hb : (u : ZMod q) - w ≠ 0)
    (hpw : (((u : ZMod q) + w) / (u - w)) ^ (p ^ (a + 1)) = 1)
    {r : ℕ} (hr : Odd r) (hrp : ¬p ∣ r) :
    quadraticChar (ZMod q) (1 + (((u : ZMod q) + w) / (u - w)) ^ r) = J(2 | p) := by
  have hh := odd_double_symbol u hp hq.out ho hN he hr hrp
  have hr1 : (r : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hrp).symm
  have hsq : quadraticChar (ZMod q) (S u r : ZMod q) ^ 2 = 1 := by
    rw [char_eq_symbol, quotient_symbol u hp hq.out ho hN he hr hrp, jacobiSym.sq_one hr1]
  have hev : Even (r + p ^ (a + 1)) := hr.add_odd ho.pow
  have hpow : quadraticChar (ZMod q) (((u : ZMod q) - w) ^ (r + p ^ (a + 1))) = 1 := by
    obtain ⟨k, hk⟩ := hev
    rw [hk, ← two_mul, pow_mul', quadraticChar_sq_one' (pow_ne_zero _ hb)]
  rw [← char_eq_symbol, ← char_eq_symbol, residue_expression u hw hw0 h2 hb hpw r,
    map_mul, map_mul, hpow, one_mul, mul_assoc, ← sq, hsq, mul_one] at hh
  exact hh

private theorem ratio_sign_unit {p q z : ℕ} (hp : p.Prime) [hq : Fact q.Prime]
    (ho : Odd p) (hN : p ∣ u ^ 2 + 1) (a : ℕ)
    (he : S (tracePart u (p ^ a)) p = p * (q * z ^ 2))
    {w : ZMod q} (hw : w ^ 2 = (u : ZMod q) ^ 2 + 1) (hw0 : w ≠ 0) (h2 : (2 : ZMod q) ≠ 0)
    (hb : (u : ZMod q) - w ≠ 0)
    (hor : orderOf (((u : ZMod q) + w) / (u - w)) = p ^ (a+1))
    (r : ℕ) (hr : ¬p ∣ r) :
    quadraticChar (ZMod q) (1 + (((u : ZMod q) + w) / (u - w)) ^ r) = J(2 | p) := by
  have hdp := dvd_pow_self p (Nat.succ_ne_zero a)
  have hpw := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hor)
  rcases Nat.even_or_odd r with heven | hodd
  · have hodd' := heven.add_odd (show Odd (p ^ (a+1)) from ho.pow)
    have hn : ¬p ∣ r + p ^ (a+1) := fun hd => hr ((Nat.dvd_add_iff_left hdp).mpr hd)
    have hh := ratio_sign u hp ho hN he hw hw0 h2 hb hpw hodd' hn
    rw [pow_add, hpw, mul_one] at hh
    exact hh
  · exact ratio_sign u hp ho hN he hw hw0 h2 hb hpw hodd hr

private theorem ratio_sign_full {p q z : ℕ} (hp : p.Prime) [hq : Fact q.Prime]
    (ho : Odd p) (hN : p ∣ u ^ 2 + 1) (a : ℕ)
    (he : S (tracePart u (p ^ a)) p = p * (q * z ^ 2))
    {w : ZMod q} (hw : w ^ 2 = (u : ZMod q) ^ 2 + 1) (hw0 : w ≠ 0) (h2 : (2 : ZMod q) ≠ 0)
    (hb : (u : ZMod q) - w ≠ 0)
    (hor : orderOf (((u : ZMod q) + w) / (u - w)) = p ^ (a+1))
    (r : ℕ) (hr : ¬p ^ (a+1) ∣ r) :
    quadraticChar (ZMod q) (1 + (((u : ZMod q) + w) / (u - w)) ^ r) = J(2 | p) := by
  induction a generalizing u w r with
  | zero =>
    rw [pow_one] at hr
    exact ratio_sign_unit u hp ho hN _ he hw hw0 h2 hb hor r hr
  | succ a ih =>
    let g := ((u : ZMod q) + w) / (u - w)
    by_cases hrp : p ∣ r
    case neg => exact ratio_sign_unit u hp ho hN _ he hw hw0 h2 hb hor r hrp
    obtain ⟨s, rfl⟩ := hrp
    have hrs : ¬p^(a+1) ∣ s := by
      intro hd
      exact hr (by rw [pow_succ' _ (a+1)]; exact mul_dvd_mul (dvd_refl _) hd)
    let v := tracePart u p
    let W := (S u p : ZMod q) * w
    have hn : v ^ 2 + 1 = (u ^ 2 + 1) * S u p ^ 2 := norm_odd u ho
    have hN' : p ∣ v ^ 2 + 1 := hn.symm ▸ dvd_mul_of_dvd_left hN _
    have he' : S (tracePart v (p ^ a)) p = p * (q * z ^ 2) := by
      unfold v
      rw [← trace_composition u ho, ← pow_succ']
      exact he
    have hw' : W ^ 2 = (v : ZMod q) ^ 2 + 1 := by
      have hh := congrArg (fun x : ℕ => (x : ZMod q)) hn
      push_cast at hh
      rw [hh, mul_comm, ← hw, ← mul_pow]
    have ha' : (v : ZMod q) + W = ((u : ZMod q) + w) ^ p := by
      rw [eval_coeff u hw, ← S_cast, ← tracePart_cast, Int.cast_natCast, Int.cast_natCast]
    have hb' : (v : ZMod q) - W = ((u : ZMod q) - w) ^ p := by
      have hnw : (-w) ^ 2 = (u : ZMod q) ^ 2 + 1 := by rw [neg_sq, hw]
      rw [sub_eq_add_neg, sub_eq_add_neg, eval_coeff u hnw, ← S_cast, ← tracePart_cast,
        Int.cast_natCast, Int.cast_natCast, mul_neg]
    have heq : ((v : ZMod q) + W) / (v - W) = g ^ p := by rw [ha', hb', ← div_pow]
    have hord : orderOf (((v : ZMod q) + W) / (v - W)) = p ^ (a+1) := by
      change orderOf g = _ at hor
      rw [heq, orderOf_pow' _ hp.ne_zero, hor,
        Nat.gcd_eq_right (dvd_pow_self _ (Nat.succ_ne_zero _)), pow_succ _ (a+1),
        Nat.mul_div_cancel _ hp.pos]
    have hw0' : W ≠ 0 := by
      intro hz
      have hh := pow_ne_zero p hb
      rw [← hb', hz, sub_zero] at hh
      rw [hz, add_zero, sub_zero, div_self hh, orderOf_one] at hord
      exact (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)).ne hord
    have hbb : (v : ZMod q) - W ≠ 0 := by rw [hb']; exact pow_ne_zero _ hb
    have h := ih v hN' he' hw' hw0' hbb hord s hrs
    rw [heq, ← pow_mul] at h
    exact h

private theorem layer_divisor {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : Odd p) (hne : q ≠ p) (hqs : q ∣ S (tracePart u (p ^ a)) p) :
    q ∣ S u (p ^ (a + 1)) ∧ ¬q ∣ (u ^ 2 + 1) * S u (p ^ a) ^ 2 ∧
    q % 4 = 1 ∧ (p ^ (a + 1) ∣ q - 1 ∨ p ^ (a + 1) ∣ q + 1) := by
  have he := last_step_away _ hp hq hne hqs
  rw [norm_odd u ho.pow] at he
  rw [pow_succ p a]
  have hqS : q ∣ S u (p ^ a * p) := by
    rw [S_composition u ho.pow]
    exact dvd_mul_of_dvd_right hqs _
  refine ⟨hqS, he, ?_⟩
  have h := rank_last_step u hp hq (ho.pow.mul ho)
    (show p ^ (a+1) ∣ p ^ a * p by rw [pow_succ]) hqS he
  rwa [pow_succ] at h

/-- A prime carrying the entire squarefree part of the layer after
removing p has size at least the square of the new index, provided
it splits on that index. -/
theorem singleton_bound {p q z a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : Odd p) (hN : p ∣ u ^ 2 + 1)
    (he : S (tracePart u (p ^ a)) p = p * (q * z ^ 2))
    (hs : p ^ (a+1) ∣ q - 1) : (p ^ (a+1)) ^ 2 ≤ q := by
  letI : Fact q.Prime := ⟨hq⟩
  have hne : q ≠ p := by
    intro heq
    have := hq.two_le
    have hs' := (dvd_pow_self p (Nat.succ_ne_zero a)).trans hs
    have := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) hs'
    omega
  have hqs : q ∣ S (tracePart u (p ^ a)) p := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨hd, hqp, h4, _⟩ := layer_divisor u hp hq ho hne hqs
  have hNq : ¬q ∣ (u ^ 2 + 1) := fun h => hqp (dvd_mul_of_dvd_left h _)
  have hqY : ¬q ∣ S u (p ^ a) := fun h => hqp (dvd_mul_of_dvd_right
    (dvd_pow h (by decide : 2 ≠ 0)) _)
  have hqo := (S_odd u ho.pow).of_dvd_nat hd
  obtain ⟨w, hw⟩ := split_at_one u ho.pow hd hs
  have hw0 : w ≠ 0 := by
    intro hz
    apply hNq
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [← hw, hz, zero_pow (by decide : 2 ≠ 0)]
  have he1 : ((u : ZMod q) + w) * (u - w) = -1 := by linear_combination -hw
  have hne1 : ((u : ZMod q) + w) * (u - w) ≠ 0 := by
    rw [he1]
    exact neg_ne_zero.mpr one_ne_zero
  have ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne1
  let g := ((u : ZMod q) + w) / (u - w)
  have hrank := rank_iff u hqo hw hw0 hb
  have hor : orderOf g = p ^ (a+1) := by
    have hg : orderOf g ∣ p ^ (a+1) := (hrank _).mpr hd
    refine Nat.dvd_antisymm hg ?_
    have hnd : ¬orderOf g ∣ p ^ a := mt (hrank _).mp hqY
    rw [pow_succ] at hg
    exact full_power hp hg hnd (by rw [pow_succ])
  have htwo : (2 : ZMod q) ≠ 0 := by
    have hnd : ¬q ∣ 2 := fun hd2 => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hd2
      have := hq.two_le
      omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp hnd
  have hF : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsign : J(2 | p) = 1 ∨ J(2 | p) = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    exact Int.gcd_natCast_natCast 2 p ▸ (Nat.coprime_two_left.mpr ho).gcd_eq_one
  have hsub := ratio_sign_full u hp ho hN a he hw hw0 htwo hb hor
  have hbound := ProjectiveCharacter.split_subgroup_bound (div_ne_zero ha hb) hor ho.pow
    htwo hF (by rwa [ZMod.card]) hsign hsub
  rwa [ZMod.card] at hbound

private theorem cofactor_bounds {p w a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) (hw : S (tracePart u (p ^ a)) p = p * w)
    {q : ℕ} (hq : q.Prime) (hqw : q ∣ w) :
    p ^ (a+1) < q ∧ (p ^ (a+1) ∣ q - 1 ∨ p ^ (a+1) ∣ q + 1) ∧
    ¬q ∣ (u ^ 2 + 1) * S u (p ^ a) ^ 2 := by
  have hn : p ∣ tracePart u (p ^ a) ^ 2 + 1 := by
    rw [norm_odd u ho.pow]
    exact dvd_mul_of_dvd_left hd _
  have hne : q ≠ p := by
    intro he
    subst q
    apply (valuation_one _ hp ho hn).2
    rw [hw, pow_two]
    exact mul_dvd_mul (dvd_refl _) hqw
  have hqs : q ∣ S (tracePart u (p ^ a)) p := by
    rw [hw]
    exact dvd_mul_of_dvd_right hqw _
  obtain ⟨_, he, h4, hs⟩ := layer_divisor u hp hq ho hne hqs
  have hl := lower_bound hq h4 ho.pow hs
  have hgt : 1 < p ^ (a+1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  refine ⟨?_, hs, he⟩
  rcases hl with h | h <;> omega

private theorem squares_of_divisors {p w a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) (hw : S (tracePart u (p ^ a)) p = p * w) (hw0 : w ≠ 0)
    {z : ℕ} (hz : z ∣ w) : (z : ZMod p) ^ 2 = 1 := by
  have hz0 : z ≠ 0 := ne_zero_of_dvd_ne_zero hw0 hz
  have he := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.prod_primeFactors_pow_factorization hz0)
  simp only [Nat.cast_prod, Nat.cast_pow] at he
  rw [he, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro q hq
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hwq := (Nat.dvd_of_mem_primeFactors hq).trans hz
  have hh := (cofactor_bounds u hp ho hd hw hpr hwq).2.1
  rw [← pow_mul, mul_comm, pow_mul]
  rcases side_sign hpr (dvd_pow_self p (Nat.succ_ne_zero a)) hh with h | h <;> rw [h] <;> simp

private theorem small_is_prime {p w c a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) (hw : S (tracePart u (p ^ a)) p = p * w)
    (hcd : c ∣ w) (hc1 : 1 < c) (hsmall : c < (p ^ (a+1)) ^ 2) : c.Prime := by
  have hdiv : ∀ t : ℕ, 1 < t → t ∣ c → p ^ (a+1) < t := by
    intro a ha hac
    have hma := Nat.minFac_dvd a
    exact lt_of_lt_of_le (cofactor_bounds u hp ho hd hw
      (Nat.minFac_prime ha.ne') (hma.trans (hac.trans hcd))).1
      (Nat.le_of_dvd (by omega) hma)
  refine Nat.prime_def_lt'.mpr ⟨hc1, ?_⟩
  rintro a ha hlt ⟨b, hb⟩
  have hb' : 1 < b := by
    by_contra! h
    interval_cases b <;> simp_all
  have hh := hdiv a ha ⟨b, hb⟩
  have hhb := hdiv b hb' (by rw [hb]; exact dvd_mul_left _ _)
  rw [hb, pow_two (p ^ (_+1))] at hsmall
  exact hsmall.not_ge (Nat.mul_le_mul hh.le hhb.le)

/-- If p is an odd prime dividing u²+1, the ratio of successive
prime-power coefficients after removing p and any square is at least
the square of the full new index. -/
theorem layer_cofactor_bound {p c z a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) (he : S (tracePart u (p ^ a)) p = p * (c * z ^ 2)) :
    (p ^ (a+1)) ^ 2 ≤ c := by
  let v := tracePart u (p ^ a)
  have hn : p ∣ v ^ 2 + 1 := by
    unfold v
    rw [norm_odd u ho.pow]
    exact dvd_mul_of_dvd_left hd _
  by_contra! hsmall
  have hw0 : c * z ^ 2 ≠ 0 := by
    intro hz
    have := (S_odd (tracePart u (p ^ a)) ho).pos
    simp [he, hz] at this
  have hc : 1 < c := by
    have hc0 : c ≠ 0 := left_ne_zero_of_mul hw0
    by_contra! h
    have hc1 : c = 1 := by omega
    apply not_square_mul v ho hp.prime.not_isSquare (fun _ _ h' => h'.trans hn) ho
    refine ⟨p * z, ?_⟩
    unfold v
    rw [he, hc1]
    ring
  have hcp := small_is_prime u hp ho hd he (dvd_mul_right c _) hc hsmall
  have hz := squares_of_divisors u hp ho hd he hw0
    (show z ∣ c * z ^ 2 from dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have hcmod := quotient_one v hp ho hn he
  rw [Nat.cast_mul, Nat.cast_pow, hz, mul_one] at hcmod
  have hc1 : (1 : ZMod p) = (c : ZMod p) := hcmod.symm
  have hs : p ∣ c - 1 := (Nat.modEq_iff_dvd' hc.le).mp
    ((ZMod.natCast_eq_natCast_iff 1 c p).mp (by simpa using hc1))
  have hall := cofactor_bounds u hp ho hd he hcp (dvd_mul_right c _)
  have hfull : p ^ (a+1) ∣ c - 1 := by
    rcases hall.2.1 with h | h
    · exact h
    have h' := (dvd_pow_self p (Nat.succ_ne_zero a)).trans h
    have h2 : p ∣ 2 := (Nat.dvd_add_iff_right hs).mpr (by rwa [show c-1+2=c+1 by omega])
    have := Nat.le_of_dvd (show 0 < 2 by decide) h2
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  exact hsmall.not_ge (singleton_bound u hp hcp ho hd he hfull)

/-- The layer contributes squarefree primes outside both the base
radicand and the preceding coefficient. -/
theorem layer_exterior_kernel {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) (a : ℕ) :
    ∃ c z : ℕ, Squarefree c ∧ S (tracePart u (p ^ a)) p = p * (c * z ^ 2) ∧
      c.Coprime ((u ^ 2 + 1) * S u (p ^ a) ^ 2) ∧ (p ^ (a+1)) ^ 2 ≤ c ∧
      ∀ q : ℕ, q.Prime → q ∣ c →
        p ^ (a+1) < q ∧ (p ^ (a+1) ∣ q - 1 ∨ p ^ (a+1) ∣ q + 1) := by
  have hn : p ∣ tracePart u (p ^ a) ^ 2 + 1 := by
    rw [norm_odd u ho.pow]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨w, hw⟩ := (valuation_one _ hp ho hn).1
  obtain ⟨c, z, he, hc⟩ := Nat.sq_mul_squarefree w
  have hcz : c ∣ w := ⟨z ^ 2, by rw [← he, mul_comm]⟩
  have heq : S (tracePart u (p ^ a)) p = p * (c * z ^ 2) := by rw [hw, ← he, mul_comm c]
  have hall := fun (q : ℕ) (hq : q.Prime) (hdq : q ∣ c) =>
    cofactor_bounds u hp ho hd hw hq (hdq.trans hcz)
  refine ⟨c, z, hc, heq, ?_, layer_cofactor_bound u hp ho hd heq,
    fun q hq hqc => ⟨(hall q hq hqc).1, (hall q hq hqc).2.1⟩⟩
  apply Nat.coprime_of_dvd
  exact fun q hq hqc => (hall q hq hqc).2.2

@[simp] theorem trace_one : tracePart u 1 = u := by
  simp [tracePart, X, unitBase]

theorem prime_cofactor_bound {p c z : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) (he : S u p = p * (c * z ^ 2)) : p ^ 2 ≤ c := by
  simpa using layer_cofactor_bound u (a := 0) hp ho hd (c := c) (z := z) (by simpa using he)

theorem prime_exterior_kernel {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) :
    ∃ c z : ℕ, Squarefree c ∧ S u p = p * (c * z ^ 2) ∧ c.Coprime (u ^ 2 + 1) ∧
      p ^ 2 ≤ c ∧ ∀ q : ℕ, q.Prime → q ∣ c → p < q ∧ (p ∣ q - 1 ∨ p ∣ q + 1) := by
  simpa using layer_exterior_kernel u hp ho hd 0

/-- Repeated prime layers contribute disjoint supports. -/
theorem prime_power_kernel {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ u ^ 2 + 1) (a : ℕ) :
    ∃ c z : ℕ, Squarefree c ∧ S u (p ^ a) = p ^ a * (c * z ^ 2) ∧
      c.Coprime (u ^ 2 + 1) ∧ p ^ (a * (a + 1)) ≤ c := by
  induction a with
  | zero => exact ⟨1, 1, by simp⟩
  | succ a ih =>
    obtain ⟨c, z, hc, he, hco, hl⟩ := ih
    obtain ⟨d, y, hd', he', hdco, hl', _⟩ := layer_exterior_kernel u hp ho hd a
    have hcS : c ∣ S u (p ^ a) := he.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hcd : c.Coprime d :=
      (hdco.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow hcS (by decide : 2 ≠ 0)) _)).symm
    refine ⟨c * d, z * y, (Nat.squarefree_mul hcd).mpr ⟨hc, hd'⟩, ?_,
      hco.mul_left (hdco.of_dvd_right (dvd_mul_right _ _)), ?_⟩
    · rw [pow_succ, S_composition u ho.pow, he, he']
      ring
    · refine le_trans ?_ (Nat.mul_le_mul hl hl')
      rw [← pow_mul, ← pow_add, show (a+1)*(a+1+1) = a*(a+1)+(a+1)*2 by ring]

end PellLucasSymbols

#print axioms PellLucasSymbols.split_at_one
#print axioms PellLucasSymbols.singleton_bound
#print axioms PellLucasSymbols.layer_cofactor_bound
#print axioms PellLucasSymbols.layer_exterior_kernel
#print axioms PellLucasSymbols.prime_cofactor_bound
#print axioms PellLucasSymbols.prime_exterior_kernel
#print axioms PellLucasSymbols.prime_power_kernel
