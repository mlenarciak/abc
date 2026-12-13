module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Scale
public import DigitChannels

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport

open Real

/-- Parameters for the one-target criterion.
All integer-valued except `H` (target log-height) and `X` (an auxiliary scale). -/
structure Params where
  /-- Witt length; also the master scale. -/
  s : ℕ
  /-- Digit parameter. -/
  k : ℕ
  /-- Log-height. -/
  H : ℝ
  /-- `H^(1/1000)` -/
  X : ℝ
  /-- Multiplicity parameter in transport. -/
  q : ℕ
  /-- Probe degree parameter. -/
  T : ℕ
  s_lo : 10 ^ 10 ≤ (s : ℝ)
  W : ℝ
  W_lo : 100 ≤ W
  W_hi : W ≤ (s:ℝ)
  k_lo : exp (72000000000000000000000000000000 * ((s : ℝ) ^ 42 + (s : ℝ) ^ 41) * W^6 * packetScale s) ≤ k
  X_pos : 0 < X
  X_lo : gap s k ≤ X^5
  H_eq : H = X ^ 1000
  q_lo : H ^ 3 ≤ q
  q_hi : (q : ℝ) ≤ H ^ 4
  T_eq : (T : ℝ) = (1 / (12000 * (s : ℝ))) * (width s k : ℝ)^2 * (q : ℝ)

namespace Params

variable (P : Params)

/-! ## Positivity -/

lemma s_pos : 0 < (P.s : ℝ) := lt_of_lt_of_le (by norm_num) P.s_lo
lemma one_le_W : 1 ≤ P.W := (by norm_num : (1:ℝ) ≤ 100).trans P.W_lo
lemma W_pos : 0 < P.W := zero_lt_one.trans_le P.one_le_W
lemma k_pos : 0 < (P.k : ℝ) := (exp_pos _).trans_le P.k_lo
lemma H_pos : 0 < P.H := P.H_eq.symm ▸ pow_pos P.X_pos _
lemma q_pos : 0 < (P.q : ℝ) := (pow_pos P.H_pos _).trans_le P.q_lo

lemma T_pos : 0 < (P.T : ℝ) := by
  rw [P.T_eq]
  have hw : 0 < (width P.s P.k:ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  exact mul_pos (mul_pos (one_div_pos.mpr (mul_pos (by norm_num) P.s_pos)) (pow_pos hw _)) P.q_pos

instance : NeZero P.s := ⟨(Nat.cast_pos.mp P.s_pos).ne'⟩
instance : NeZero P.k := ⟨(Nat.cast_pos.mp P.k_pos).ne'⟩
instance : NeZero P.q := ⟨(Nat.cast_pos.mp P.q_pos).ne'⟩
instance : NeZero P.T := ⟨(Nat.cast_pos.mp P.T_pos).ne'⟩

/-! ## Master scale for assembly -/

/-- Input dimension bound. The number of channels is its square. -/
def Q : ℕ := width P.s P.k

/-- The obstruction scale used at these parameters. -/
def σ : DigitTransport.Scale :=
  ⟨P.s, P.s_lo, P.Q ^ 2, pow_pos (width_pos _ _) 2, P.W, P.W_lo, P.W_hi⟩

/-! ## Auxiliary primes -/

/-- All primes in the closed interval. -/
irreducible_def primes : Finset ℕ :=
  (Finset.Icc ⌈P.H ^ 50⌉₊ ⌊P.H ^ 100⌋₊).filter Nat.Prime

lemma mem_primes {p : ℕ} :
    p ∈ P.primes ↔ (P.H ^ 50 ≤ p ∧ (p : ℝ) ≤ P.H ^ 100) ∧ p.Prime := by
  rw [primes_def, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (pow_nonneg P.H_pos.le _)]

lemma prime_lo (ℓ : P.primes) : P.H ^ 50 ≤ (ℓ.val : ℝ) :=
  (P.mem_primes.mp ℓ.property).1.1

lemma prime_hi (ℓ : P.primes) : (ℓ.val : ℝ) ≤ P.H ^ 100 :=
  (P.mem_primes.mp ℓ.property).1.2

lemma prime (ℓ : P.primes) : ℓ.val.Prime :=
  (P.mem_primes.mp ℓ.property).2

/-! ## Labels -/

/-- One target (`none`) and its cheap replacements. -/
abbrev Label := Option ↥P.primes

/-- Height allowance for each label. -/
def height : P.Label → ℝ
  | none => P.T * P.H
  | some _ => P.T * P.X ^ 995

lemma height_pos : ∀ i, 0 < P.height i
  | none => mul_pos P.T_pos P.H_pos
  | some _ => mul_pos P.T_pos (pow_pos P.X_pos _)

end Params
end OAI.NumberTheory.ABC.DigitTransport
