module

public import AspectScale

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scale of the finite obstruction

We fix the parameters of Theorem 'Finite obstruction' explicitly using a
single scale `S`. The number of channels `n` can be chosen later and can be
arbitrarily large for fixed `S`. In the classical abc proof, `S` need be only
exponential in the inverse of the radical deficit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport

/-- Master scale `S` and number of channels `n`. -/
structure Scale where
  /-- Upper bound on initial parameters such as Witt length. -/
  S : ℝ
  hS : 10 ^ 10 ≤ S
  /-- Number of channels. -/
  n : ℕ
  hn : 1 ≤ n
  /-- Inverse accuracy for the polynomial transfer. -/
  W : ℝ
  W_lo : 100 ≤ W
  W_hi : W ≤ S

namespace Scale

variable (σ : Scale)

lemma one_le_W : 1 ≤ σ.W := (by norm_num : (1:ℝ) ≤ 100).trans σ.W_lo
lemma W_pos : 0 < σ.W := zero_lt_one.trans_le σ.one_le_W

/-- Certificate degree factor. -/
def Cstar : ℝ := σ.S + 3

/-- Increase the accuracy until the original slot bound becomes active. -/
def precision : ℝ := min (115 * σ.W) σ.S

def rho : ℝ := 1 / (4*σ.precision)

/-- Local saving factor. -/
def zeta : ℝ := 1 / σ.S

/-- Input mask budget. -/
def B : ℝ := 589824000000000000 * σ.S ^ 13 * σ.W^3 * packetScale σ.S

/-- Number of tests in activation up to this size. -/
def mstar : ℕ := ⌈Real.exp (40 * σ.n * σ.B)⌉₊

/-- Required separation of heights. -/
def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta

/-- List length. -/
def N : ℕ := ⌈Real.exp (42 * σ.n * σ.B)⌉₊

/-- Degree per-channel conversion (polarization). -/
def gamma : ℝ := 1 / (104 * σ.S)

/-- Packet aperture. -/
def a : ℝ := 1 / (2000000 * σ.S ^ 2)

/-- Tolerated fraction of unrestricted channels. -/
def beta : ℝ := 1 / (50000 * σ.S * σ.W)

/-- Initial leakage exponent. -/
def lam : ℝ := 1 / (12 * σ.S ^ 2)

/-- Follow-on leakage exponent. -/
def kappa : ℝ := 4608000 * σ.S * σ.W

/-- Output mask budget multiplier. -/
def cmask : ℝ := 40000000 * σ.S ^ 3 * σ.W

end Scale
end OAI.NumberTheory.ABC.DigitTransport
