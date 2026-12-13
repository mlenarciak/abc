module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.ABC.Effective.Rational.Case
public import OAI.NumberTheory.ABC.Effective.Statement
import all OAI.NumberTheory.ABC.Effective.Rational.ParameterChoice
import all OAI.NumberTheory.ABC.Effective.Rational.Deduction
import OAI.NumberTheory.ABC.Effective.OneTarget
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing

/-!
The least sufficient log height for a fixed deficit in the unmodified
parameter interface of OpenAI's effective proof, revision 0a7d702.
The ordinary Lean import-all facility lets the proof use the degree
construction and the conversion from Case to Example inside their files.
-/
@[expose] public section
noncomputable section

namespace ABCHeight
open Real OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OAI.NumberTheory.ABC.Effective.Rational

def length (η : ℝ) : ℕ := ⌈exp (4000 / η)⌉₊

def digits (s : ℕ) : ℕ := 2 ^ ⌈(s : ℝ)^300 / log 2⌉₊

def cost (s : ℕ) : ℝ := exp (1000 * (digits s : ℝ)^10000)

def threshold (η : ℝ) : ℝ := cost (length η)

theorem log2pos : 0 < log 2 := log_pos (by norm_num)

theorem digit_iff {s k : ℕ} (hk : ∃ l : ℕ, k = 2 ^ l) :
    digits s ≤ k ↔ exp ((s:ℝ)^300) ≤ (k:ℝ) := by
  obtain ⟨l, rfl⟩ := hk
  unfold digits
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2), Nat.ceil_le,
    div_le_iff₀ log2pos, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]

theorem length_iff {η : ℝ} (hη : 0 < η) {s : ℕ} (hs : 0 < (s:ℝ)) :
    length η ≤ s ↔ 40 ≤ (η/100)*log s := by
  rw [length, Nat.ceil_le, ← Real.le_log_iff_exp_le hs, div_le_iff₀ hη]
  constructor <;> intro H <;> linarith

theorem length_min {η : ℝ} (hη : 0 < η) (hi : η ≤ 1) :
    (10:ℝ)^10 ≤ length η := by
  have H : (4000:ℝ) ≤ 4000/η := (le_div_iff₀ hη).mpr (by linarith)
  apply le_trans _ (Nat.le_ceil _)
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have h10 : log 10 ≤ 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  push_cast
  linarith

/-- All scales usable with the prescribed loss have log height at least this large. -/
theorem necessary {η : ℝ} (hη : 0 < η) (P : Params)
    (hi : 40 ≤ (η/100) * log P.s) : threshold η ≤ P.H := by
  have hs := (length_iff hη P.s_pos).mpr hi
  have hk : digits (length η) ≤ P.k :=
    (digit_iff P.k_pow).mpr ((Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hs) 300)).trans P.k_lo)
  have he : exp ((digits (length η) : ℝ)^10000) ≤ P.X :=
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hk) _)).trans P.X_lo
  have h := pow_le_pow_left₀ (Real.exp_pos _).le he 1000
  rw [← Real.exp_nat_mul, ← P.H_eq, Nat.cast_ofNat] at h
  exact h

/-- Realize any prescribed admissible length, with least possible digit parameter. -/
theorem realize {s : ℕ} {H : ℝ} (hs : (10:ℝ)^10 ≤ s)
    (hH : cost s ≤ H) : ∃ P : Params, P.H = H ∧ P.s = s := by
  let k := digits s
  let X := exp (log H / 1000)
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hkpow : ∃ l : ℕ, k = 2 ^ l := ⟨_, rfl⟩
  have hk : exp ((s:ℝ)^300) ≤ (k:ℝ) := (digit_iff hkpow).mp le_rfl
  have hpos : 0 < H := lt_of_lt_of_le (exp_pos _) hH
  have hx : exp ((k:ℝ)^10000) ≤ X := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm]
    exact (Real.le_log_iff_exp_le hpos).mpr hH
  have he : H = X^1000 := by
    unfold X
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (1000:ℝ)*(log H / 1000) = log H by ring,
      Real.exp_log hpos]
  have le_exp (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  have sk : (s:ℝ)^4 ≤ k :=
    (pow_le_pow_right₀ hs1 (by decide : 4 ≤ 300)).trans ((le_exp _).trans hk)
  have hk1 := (one_le_pow₀ (n := 4) hs1).trans sk
  have kx : (k:ℝ) ≤ X :=
    (le_self_pow₀ hk1 (by decide : 10000 ≠ 0)).trans ((le_exp _).trans hx)
  have xh : X ≤ H := he.symm ▸ le_self_pow₀ (hk1.trans kx) (by decide)
  obtain ⟨q,T,hlo,hhi,ht⟩ := degree k (by linarith : 2 ≤ (s:ℝ)) (sk.trans (kx.trans xh))
  exact ⟨⟨s,k,H,X,q,T,hs,hkpow,hk,hx,he,hlo,hhi,ht⟩, rfl, rfl⟩

theorem scales {η H : ℝ} (hη : 0 < η) (hi : η ≤ 1)
    (hH : threshold η ≤ H) :
    ∃ P : Params, P.H = H ∧ 40 ≤ (η/100)*log P.s := by
  obtain ⟨P,hP,hs⟩ := realize (length_min hη hi) hH
  exact ⟨P, hP, (length_iff hη P.s_pos).mp hs.ge⟩

theorem feasible_iff {η H : ℝ} (hη : 0 < η) (hi : η ≤ 1) :
    (∃ P : Params, P.H = H ∧ 40 ≤ (η/100)*log P.s) ↔ threshold η ≤ H := by
  refine ⟨?_, scales hη hi⟩
  rintro ⟨P,rfl,h⟩
  exact necessary hη P h

/-- Apply the original one-target obstruction with the minimizing parameters. -/
theorem radical_bound {η : ℝ} (hη : 0 < η) (hi : η ≤ 1)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : threshold η ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) := by
  obtain ⟨t, rfl, ab⟩ := OAI.NumberTheory.ABC.Rational.reorder ha hb hadd cop
  rw [← ab]
  change (1-η)*t.H < t.R
  obtain ⟨P, hp, init⟩ := scales hη hi hH
  by_contra! low
  let C : Case :=
    { toParams := P
      ε := η/100
      t := t
      εpos := by positivity
      εle := by linarith
      init := init
      H_target := hp
      deficit := by rwa [show 100 * (η/100) = η by ring] }
  obtain ⟨e⟩ := OAI.NumberTheory.ABC.Effective.Rational.build Line.nonvanishing C
  exact one_target _ _ e

#print axioms feasible_iff
#print axioms radical_bound

end ABCHeight
