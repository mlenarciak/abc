module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Fold.Padding
import DigitTransport.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.ABC.Decoder.Group

/-!
# Tiny masks for folding

* Basic facts on reduction of masks.
* Integer residue mod ℓ^s ≤ exp X²
* Bounds on hub-scale boxes and reduced masks.

The notations here help keep the folding construction separate from
the proof of the bridge.
-/

public section

namespace OAI.NumberTheory.ABC.DigitTransport.Params
open ABC Decoder Transport Fold Real
open ABCHeight.Filiform (Tiny reduce)

variable (p : Params)

lemma modulus_small (ℓ : p.primes) :
    ((ℓ.val ^ p.s : ℕ) : ℝ) ≤ exp (p.X ^ 2) := by
  rw [Nat.cast_pow]
  calc
    _ ≤ (p.H ^ 100) ^ p.s := pow_le_pow_left₀ (by positivity) (p.prime_hi ℓ) _
    _ ≤ exp (p.X ^ 2) := by
      rw [← log_le_iff_le_exp (by have := p.H_pos; positivity),
        log_pow, log_pow, ← mul_assoc, mul_comm _ (↑(100 : ℕ) : ℝ), sq p.X]
      have : (↑(100 : ℕ) : ℝ) * p.s ≤ p.X := by
        calc
          _ ≤ (p.s : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (Nat.cast_nonneg _)
          _ ≤ p.k := (pow_le_pow_right₀ p.one_le_s (by decide)).trans p.s_pow
          _ ≤ p.X := p.k_le_X
      exact mul_le_mul_of_nonneg_left p.log_H (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right this p.X_pos.le)

lemma tiny_box {A : ℝ} (hA : A ≤ (p.s : ℝ) ^ 220) (x : ABCHeight.Filiform.Box p.s A) : Tiny p.X x.val := by
  intro r
  refine (x.inside r).trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ ABCHeight.Filiform.weight r * (p.s : ℝ) ^ 220 := by gcongr
    _ ≤ (p.s : ℝ) ^ 221 := by
      rw [pow_succ' _ 220]
      gcongr
      exact ABCHeight.Filiform.weight_le (NeZero.pos p.s) _
    _ ≤ p.X := (pow_le_pow_left₀ p.s_pos.le p.s_le_k _).trans ((pow_le_pow_right₀ p.one_le_k (by decide)).trans p.k_pow_le)

lemma small_mod (ℓ : p.primes) (z : ℤ) :
    |((z % (ℓ.val ^ p.s : ℕ) : ℤ) : ℝ)| ≤ exp (p.X ^ 2) := by
  refine le_trans ?_ (p.modulus_small ℓ)
  have h : 0 < ((ℓ.val ^ p.s : ℕ) : ℤ) := by exact_mod_cast pow_pos (p.prime ℓ).pos p.s
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans
    (Int.emod_lt_of_pos z h).le

lemma tiny_reduce (ℓ : p.primes) (x : ABCHeight.Filiform.Mask p.s) :
    Tiny (p.X ^ 2) (reduce ℓ x) := by
  intro r
  rw [ABCHeight.Filiform.entry_reduce]
  exact p.small_mod ℓ _

lemma s_lt_prime (ℓ : p.primes) : p.s < ℓ.val := by
  exact_mod_cast (show (p.s : ℝ) < (ℓ.val : ℝ) from by scl only [p.bounds,p.prime_lo ℓ])

end OAI.NumberTheory.ABC.DigitTransport.Params
