module

/- Adapted from OpenAI's openai/math, revision 0a7d702, Apache-2.0.
   The probe degree is decoupled from two distinct sets of multiplicities. -/
public import QuadLine
public import QuadRates
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.ABC.Effective.Rational.Certificates

@[expose] public section
noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC ABC.Rational ABC.Witt ABC.Effective.Rational
open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial Filter

variable {σ : Type} {E : ℕ}

def order (M : ℕ) := max 1 ⌈Real.log M⌉₊

def divisor (u : ℝ) : ℝ :=
  let k := (max 1 ⌈Real.log (1/u)⌉₊:ℕ)
  max 56 (13*(k:ℝ) / (2*Real.log k))

lemma divisor_pos (u : ℝ) : 0 < divisor u :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<56) (le_max_left ..)

lemma order_data {s : ℕ} (hm : 10^16 ≤ s) :
    1 ≤ order s ∧ (order s:ℝ)-1 ≤ Real.log s ∧ Real.log s ≤ order s ∧
    1/8 ≤ 1/6-Real.log (4*order s)/(6*Real.log s)-1/(s:ℝ) := by
  have hm' : (10:ℝ)^16 ≤ s := by exact_mod_cast hm
  have hs : 0 < (s:ℝ) := by linarith
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by linarith)
  have hlo : (order s:ℝ)-1 ≤ Real.log s := by
    unfold order
    rw [Nat.cast_max,Nat.cast_one]
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (Nat.ceil_lt_add_one hl).le)
  have hhi : Real.log s ≤ order s := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  obtain ⟨hl',_,_⟩ := order_bounds hm hlo hhi
  have hk : 0 < (order s:ℝ) := by linarith
  have h₁ : Real.log (4*order s) ≤ 19*Real.log s/100 := by
    rw [show 4*(order s:ℝ)=2^7*(order s/32) by ring,Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9,
      Real.log_le_sub_one_of_pos (by positivity : 0 < (order s:ℝ)/32),hlo,hl']
  have h₂ : Real.log (4*order s)/(6*Real.log s) ≤ 19/600 := by
    rw [div_le_iff₀ (by linarith only [hl'] : 0 < 6*Real.log s)]
    linarith only [h₁]
  have h₃ : 1/(s:ℝ) ≤ 1/4000 := by rw [div_le_iff₀ hs]; linarith only [hm']
  exact ⟨le_max_left ..,hlo,hhi,by linarith only [h₂,h₃]⟩

lemma order_lo {s : ℕ} (hm : 10^16 ≤ s) : 36 ≤ (order s:ℝ) := by
  obtain ⟨_,hk₁,hk₂,_⟩ := order_data hm
  exact (min_log (show (10:ℝ)^16 ≤ s by exact_mod_cast hm)).trans hk₂

lemma order_log_pos {s : ℕ} (hm : 10^16 ≤ s) : 0 < Real.log (order s) :=
  Real.log_pos (by linarith only [order_lo hm])

lemma divisor_eq {s : ℕ} (hm : 10^16 ≤ s) :
    divisor (1/(s:ℝ)) = 13*(order s:ℝ)/(2*Real.log (order s)) := by
  have hk := order_lo hm
  have hk0 : 0 < (order s:ℝ) := by linarith
  have hu' : 56 ≤ 13*(order s:ℝ)/(2*Real.log (order s)) := by
    have := order_log_pos hm
    rw [le_div_iff₀ (by positivity)]
    linarith only [log_limit hk,hk]
  simpa only [divisor,one_div,inv_inv,order] using max_eq_right hu'

/-- Retain the full restored first-weight saving on the smaller summand.
The clipping only affects values outside the certified parameter range. -/
def recovery (u : ℝ) : ℝ :=
  max (1/8) (min (1/6) (1/6 -
    Real.log (4*(max 1 ⌈Real.log (1/u)⌉₊:ℕ))/(6*Real.log (1/u))-u))

lemma recovery_lo (u : ℝ) : 1/8 ≤ recovery u := le_max_left ..

lemma recovery_hi (u : ℝ) : recovery u ≤ 1/6 :=
  max_le (by norm_num) (min_le_left ..)

lemma recovery_eq {s : ℕ} (hm : 10^16 ≤ s) :
    recovery (1/(s:ℝ)) = 1/6-Real.log (4*order s)/(6*Real.log s)-1/(s:ℝ) := by
  have hk := (order_data hm).1
  have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hc : 0 ≤ Real.log (4*(order s:ℝ))/(6*Real.log s) := by
    exact div_nonneg (Real.log_nonneg (by linarith only [(Nat.one_le_cast.mpr hk :
      1 ≤ (order s:ℝ))])) (mul_nonneg (by norm_num) (Real.log_nonneg hs))
  have hl := (order_data hm).2.2.2
  have hu : 1/6-Real.log (4*order s)/(6*Real.log s)-1/(s:ℝ) ≤ 1/6 := by
    linarith only [hc,show 0 ≤ 1/(s:ℝ) by positivity]
  rw [recovery,show 1/(1/(s:ℝ)) = s by simp]
  change max (1/8) (min (1/6) (1/6 -
    Real.log (4*order s)/(6*Real.log s)-1/(s:ℝ))) = _
  rw [min_eq_right hu,max_eq_right hl]

class WeakSide where
  side : Fin 3

variable [WeakSide]

def weak : Fin 3 := WeakSide.side

def axis (i : Fin 3) : Fin 3 := Equiv.swap weak 2 i

lemma axis_axis (i : Fin 3) : axis (axis i) = i := by simp [axis]

lemma axis_eq (i : Fin 3) : axis i = 2 ↔ i = weak := by
  constructor
  · intro h
    simpa [axis_axis,show axis 2 = weak by simp [axis]] using congrArg axis h
  · rintro rfl
    simp [axis]

def rateLoss (u : ℝ) : ℝ := if weak = 0 then 1/2-recovery u else 2*u

lemma rateLoss_pos {u : ℝ} (h : 0 ≤ u) : 0 ≤ rateLoss u := by
  unfold rateLoss
  split <;> linarith only [h,recovery_hi u]

lemma rateLoss_le {u : ℝ} (h : 2*u ≤ 1/2) : rateLoss u ≤ 1/2 := by
  unfold rateLoss
  split <;> linarith only [h,recovery_lo u]

def nominal (T : ℕ) (_u : ℝ) (ℓ : Fin 3) : ℕ :=
  if ℓ = weak then 2*T / 7 else 2*T

def charge (u : ℝ) (ℓ : Fin 3) : ℝ := if ℓ = weak then 1/8 - 7/(8*divisor u) + 7*u/4 else 1/8+u

omit [WeakSide] in
lemma div_bound (u : ℝ) : 1/(divisor u:ℝ) ≤ 1/56 := by
  rw [div_le_div_iff₀ (divisor_pos _) (by norm_num)]
  have h : 56 ≤ divisor u := le_max_left ..
  linarith only [h]

lemma charge_nonneg {u : ℝ} (hu : 0 ≤ u) (ℓ : Fin 3) : 0 ≤ charge u ℓ := by
  unfold charge
  rw [show 7/(8*divisor u)=7/8*(1/(divisor u:ℝ)) by ring]
  split <;> linarith only [hu,div_bound u]

variable (F : Form σ E) (u : ℝ) (T J : ℕ)

def width (ℓ : Fin 3) : ℕ :=
  ⌈F.mu (rateLoss u) ℓ * T - F.degH (charge u ℓ) (nominal T u ℓ) J ℓ⌉₊ + T

abbrev Rows := Σ ℓ : Fin 3, Mon σ (width F u T J ℓ)

def probe (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (Rows F u T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (translate z (F.h (charge u ℓ) (nominal T u ℓ) J ℓ * monomial r.2.val 1)).coeff j.val
    else 0

lemma probe_apply (z : σ → ℤ) (ℓ : Fin 3) (r : Rows F u T J) (j : Mon σ J) :
    probe F u T J z ℓ r j =
      if r.1 = ℓ then
        (translate z (F.h (charge u ℓ) (nominal T u ℓ) J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl

def CertInput : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι] {s T E : ℕ} [NeZero s]
    {u ρ : ℝ}, u = 1/(s:ℝ) → 10^16 ≤ s → s^3 + 2 ≤ T →
    0 ≤ ρ → ρ ≤ 1 → (s:ℝ)*ρ ≤ u →
    ∀ (F : Form σ E) (z : ι → σ → ℤ), (∀ i, IsLabel F (z i)) → Fintype.card σ ≤ T →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : ι),
      HasCert
        (fun i j => (z i j : W p s (ZMod p)))
        (fun i ℓ => (probe F u T ⌊ρ * T⌋₊ (z i) ℓ).map Int.cast)
        0 target (((s : ℝ) + 3) * (T * (p : ℝ) ^ (s - 1)))
        (ρ * (T * (p : ℝ) ^ (s - 1)))

end ABCHeight.Quad
