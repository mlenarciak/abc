module

/- Parameter interface for the revised digit, probe and mask construction.
   The choice of q and T adapts OpenAI's ABC/Effective/Rational/ParameterChoice.lean
   at openai/math 0a7d702, distributed under Apache-2.0. -/

public import DigitTransport.Params
import DigitTransport.Bounds

@[expose] public section
noncomputable section

namespace ABCHeight.Digits

open OAI.NumberTheory.ABC.DigitTransport Real

def exponent (s : ℝ) : ℝ := 110000000 * (s^59 + s^58)

def digits (s : ℕ) : ℕ := 2 ^ ⌈exponent s / log 2⌉₊

def cost (s : ℕ) : ℝ := exp (1000 * (digits s : ℝ)^7)

theorem digit_iff {s k : ℕ} (h : ∃ l : ℕ, k = 2 ^ l) :
    digits s ≤ k ↔ exp (exponent s) ≤ (k : ℝ) := by
  obtain ⟨l,rfl⟩ := h
  have two : 0 < log 2 := log_pos (by norm_num)
  rw [digits, Nat.pow_le_pow_iff_right (by decide : 1 < 2), Nat.ceil_le,
    div_le_iff₀ two, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]

private lemma degree {s : ℕ} (k : ℕ) {H : ℝ}
    (hs : 10^10 ≤ (s : ℝ)) (h : (s : ℝ)^4 ≤ H) :
    ∃ q T : ℕ, H^3 ≤ q ∧ (q : ℝ) ≤ H^4 ∧
      (T : ℝ) = 1 / (12000 * (s : ℝ)) * (k : ℝ)^6 * q := by
  let n := ⌈H^3⌉₊
  have s1 : 1 ≤ (s : ℝ) := by linarith only [hs]
  have H1 : 1 ≤ H := (one_le_pow₀ s1).trans h
  have H3 := one_le_pow₀ (n := 3) H1
  have hn : (n : ℝ) ≤ 2 * H^3 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans H3)).le.trans (by linarith only [H3])
  refine ⟨12000 * s * n, k ^ 6 * n, ?_, ?_, ?_⟩
  · push_cast
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) s1))
  · push_cast
    have hh : 24000 * (s : ℝ) ≤ H := by
      refine le_trans ?_ ((pow_le_pow_right₀ s1 (by decide : 2 ≤ 4)).trans h)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (Nat.cast_nonneg _)
    calc
      _ ≤ 12000 * (s : ℝ) * (2 * H^3) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = 24000 * (s : ℝ) * H^3 := by ring
      _ ≤ _ := by rw [pow_succ' H 3]; exact mul_le_mul_of_nonneg_right hh (zero_le_one.trans H3)
  · have : (s : ℝ) ≠ 0 := (zero_lt_one.trans_le s1).ne'
    push_cast
    field_simp

/-- At fixed s the least allowed power of two suffices for every H above cost s. -/
theorem realize {s : ℕ} {H : ℝ} (hs : (10:ℝ)^10 ≤ s)
    (hH : cost s ≤ H) : ∃ P : Params, P.H = H ∧ P.s = s := by
  let k := digits s
  let X := exp (log H / 1000)
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hkpow : ∃ l : ℕ, k = 2 ^ l := ⟨_,rfl⟩
  have hk : exp (exponent s) ≤ (k:ℝ) := (digit_iff hkpow).mp le_rfl
  have hp : 0 < H := (exp_pos _).trans_le hH
  have hx : exp ((k:ℝ)^7) ≤ X := by
    unfold X
    rw [exp_le_exp, le_div_iff₀ (by norm_num : (0:ℝ)<1000), mul_comm]
    exact (le_log_iff_exp_le hp).mpr hH
  have he : H = X^1000 := by
    unfold X
    rw [← exp_nat_mul, Nat.cast_ofNat, show (1000:ℝ)*(log H / 1000) = log H by ring,
      exp_log hp]
  have le_exp (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  have sk : (s:ℝ)^4 ≤ k := by
    refine le_trans ?_ ((le_exp _).trans hk)
    refine (pow_le_pow_right₀ hs1 (by decide : 4 ≤ 59)).trans ?_
    unfold exponent
    linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) s) 59,
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) s) 58]
  have hk1 := (one_le_pow₀ (n := 4) hs1).trans sk
  have kx : (k:ℝ) ≤ X :=
    (le_self_pow₀ hk1 (by decide : 7 ≠ 0)).trans ((le_exp _).trans hx)
  have xh : X ≤ H := he.symm ▸ le_self_pow₀ (hk1.trans kx) (by decide)
  obtain ⟨q,T,hlo,hhi,ht⟩ := degree k hs (sk.trans (kx.trans xh))
  exact ⟨⟨s,k,H,X,q,T,hs,hkpow,hk,hx,he,hlo,hhi,ht⟩, rfl, rfl⟩

theorem feasible_iff {s : ℕ} {H : ℝ} (hs : (10:ℝ)^10 ≤ s) :
    (∃ P : Params, P.H = H ∧ P.s = s) ↔ cost s ≤ H := by
  refine ⟨?_, realize hs⟩
  rintro ⟨P,rfl,rfl⟩
  have hk : digits P.s ≤ P.k := (digit_iff P.k_pow).mpr P.k_lo
  have he : exp ((digits P.s : ℝ)^7) ≤ P.X :=
    (exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hk) _)).trans P.X_lo
  have h := pow_le_pow_left₀ (exp_pos _).le he 1000
  rw [← exp_nat_mul, ← P.H_eq, Nat.cast_ofNat] at h
  exact h

#print axioms feasible_iff

end ABCHeight.Digits
