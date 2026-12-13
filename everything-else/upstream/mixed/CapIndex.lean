import MixedCertified

/-! Signed integer inequalities with an elementary cutoff on rational exponents. -/
namespace ABCHeight.Cap
open OAI.NumberTheory.ABC TwoNorms.Benchmark Real

/-- The clock is applied to log c, with deficit ε/(1+ε). -/
def Adequate (ε : ℝ) (j : ℕ) : Prop :=
  19 ≤ j ∧
  1.698918*((1+ε)/ε) + 0.259686*log ((1+ε)/ε) + 1.85013 ≤ j

/-- Least binary exponent k with (p+q)/p ≤ 2^k, for p > 0. -/
def bits (p q : ℕ) : ℕ := Nat.clog 2 ((p+q-1)/p + 1)

def numerator (p q : ℕ) : ℕ :=
  1698918 * (p+q) + (180002 * bits p q + 1850130)*p

/-- Entirely arithmetic upper index for the exponent increment p/q. -/
def index (p q : ℕ) : ℕ :=
  max 19 ((numerator p q - 1) / (1000000 * p) + 1)

theorem bits_spec {p q : ℕ} (hp : 0 < p) :
    p + q ≤ 2 ^ bits p q * p := by
  have h : (p+q-1)/p < 2 ^ bits p q :=
    Nat.le_pow_clog (b := 2) (by decide) ((p+q-1)/p + 1)
  have := (Nat.div_lt_iff_lt_mul hp).mp h
  omega

theorem index_examples :
    index 1 1 = 19 ∧ index 1 10 = 22 ∧ index 1 15 = 30 ∧
    index 1 63 = 112 ∧ index 1 127 = 221 := by
  decide +kernel

theorem index_ok {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Adequate ((p:ℝ) / q) (index p q) := by
  refine ⟨le_max_left .., ?_⟩
  have h : (numerator p q - 1) / (1000000 * p) < index p q :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
  have h₁ := (Nat.div_lt_iff_lt_mul (by omega : 0 < 1000000*p)).mp h
  have h₂ : numerator p q ≤ index p q * (1000000*p) := by omega
  unfold numerator at h₂
  have h₃ : (1698918:ℝ) * (p+q) + (180002 * bits p q + 1850130)*p ≤
      index p q * (1000000*p) := by exact_mod_cast h₂
  rw [show (1+(p:ℝ)/q)/((p:ℝ)/q) = ((p:ℝ)+q)/p by field_simp; ring]
  have hpos : (0:ℝ) < p := by positivity
  have hu : ((p:ℝ)+q)/p ≤ 2 ^ bits p q :=
    (div_le_iff₀ hpos).mpr (by exact_mod_cast bits_spec (q := q) hp)
  have hl := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hl
  have hcost : 0.259686*log (((p:ℝ)+q)/p) ≤ 0.180002*bits p q := by
    linarith only [hl, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (bits p q:ℝ) by positivity), Nat.cast_nonneg (α := ℝ) (bits p q)]
  refine (add_le_add_left (add_le_add_right hcost _) _).trans ?_
  field_simp
  linarith only [h₃]

theorem shifted {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hc : a.Coprime b)
    (hh : (tower j:ℝ) ≤ log c) :
    log c < (1+ε) * log (radical (a*b*c)) := by
  have hi : 1.698918 * (1 / (ε / (1 + ε))) +
      0.259686 * log (1 / (ε / (1 + ε))) + 1.85013 ≤ j := by
    rw [one_div, inv_div]
    exact hj.2
  have h := Joint.every_mixed_index Mixed.shared_input (by positivity) hj.1 hi ha hb hs hc hh
  rw [show 1-ε/(1+ε) = 1/(1+ε) by field_simp; ring,
    one_div, ← div_eq_inv_mul] at h
  exact (div_lt_iff₀' (by positivity : 0 < 1+ε)).mp h

end ABCHeight.Cap
