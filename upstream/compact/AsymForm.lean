module

/- Adapted from OpenAI's openai/math, revision 0a7d702, Apache-2.0.
   The probe degree is decoupled from two distinct sets of multiplicities. -/
public import AsymLine
public import OAI.NumberTheory.ABC.Effective.Rational.Certificates

@[expose] public section
noncomputable section

namespace ABCHeight.Asym

open OAI.NumberTheory OAI.NumberTheory.ABC ABC.Rational ABC.Witt ABC.Effective.Rational
open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial Filter

variable {σ : Type} {E : ℕ}

def nominal (T : ℕ) (ℓ : Fin 3) : ℕ := if ℓ = 2 then T/16 else 2*T

def charge (u : ℝ) (ℓ : Fin 3) : ℝ := if ℓ = 2 then 8*u else 1/8+u

variable (F : Form σ E) (u : ℝ) (T J : ℕ)

def width (ℓ : Fin 3) : ℕ :=
  ⌈F.mu (2*u) ℓ * T - F.degH (charge u ℓ) (nominal T ℓ) J ℓ⌉₊ + T

abbrev Rows := Σ ℓ : Fin 3, Mon σ (width F u T J ℓ)

def probe (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (Rows F u T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (translate z (F.h (charge u ℓ) (nominal T ℓ) J ℓ * monomial r.2.val 1)).coeff j.val
    else 0

lemma probe_apply (z : σ → ℤ) (ℓ : Fin 3) (r : Rows F u T J) (j : Mon σ J) :
    probe F u T J z ℓ r j =
      if r.1 = ℓ then
        (translate z (F.h (charge u ℓ) (nominal T ℓ) J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl

def CertInput : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι] {s T M E : ℕ} [NeZero s]
    {u ρ : ℝ}, u = 1/(M:ℝ) → 1000 ≤ M → s = M^2 → s^3 + 2 ≤ T →
    0 ≤ ρ → ρ ≤ 1 → (s:ℝ)*ρ ≤ u →
    ∀ (F : Form σ E) (z : ι → σ → ℤ), (∀ i, IsLabel F (z i)) → Fintype.card σ ≤ T →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : ι),
      HasCert
        (fun i j => (z i j : W p s (ZMod p)))
        (fun i ℓ => (probe F u T ⌊ρ * T⌋₊ (z i) ℓ).map Int.cast)
        0 target (((s : ℝ) + 3) * (T * (p : ℝ) ^ (s - 1)))
        (ρ * (T * (p : ℝ) ^ (s - 1)))

end ABCHeight.Asym
