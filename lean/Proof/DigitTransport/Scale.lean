module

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

namespace Scale

variable (σ : Scale)

/-- Certificate degree factor. -/
def Cstar : ℝ := σ.S + 3

/-- Jet radius factor. -/
def rho : ℝ := 1 / σ.S ^ 2

/-- Local saving factor. -/
def zeta : ℝ := 1 / σ.S

/-- Input mask budget. -/
def B : ℝ := 16000000000000000000000000 * σ.S ^ 49

/-- Number of tests in activation up to this size. -/
def mstar : ℕ := ⌈Real.exp (40 * σ.n * σ.B)⌉₊

/-- Required separation of heights. -/
def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta

/-- List length. -/
def N : ℕ := ⌈Real.exp (42 * σ.n * σ.B)⌉₊

/-- Degree per-channel conversion (polarization). -/
def gamma : ℝ := 1 / (12000 * σ.S)

/-- Packet aperture. -/
def a : ℝ := 1 / σ.S ^ 5

/-- Tolerated fraction of unrestricted channels. -/
def beta : ℝ := 1 / (50000 * σ.S ^ 5)

/-- Initial leakage exponent. -/
def lam : ℝ := 1 / (3 * σ.S ^ 4)

/-- Follow-on leakage exponent. -/
def kappa : ℝ := 4500000 * σ.S ^ 5

/-- Output mask budget multiplier. -/
def cmask : ℝ := 13000000 * σ.S ^ 9

end Scale
end OAI.NumberTheory.ABC.DigitTransport
