module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import OAI.NumberTheory.ABC.Cost.UpperDefs
public import DigitTransport.Cost.Stack
public import OAI.NumberTheory.ABC.Cost.Tail
import DigitTransport.Cost.DataBasic

/-!
# Picking a residue for activation

All dimensions that depend on the prime are polynomially bounded.
Consequently, given:

* a fixed integral tensor (later the "focus" of the activation),
* any fixed price width budget,

we can simultaneously

* decode,
* have price recovery on this tensor when combined with a wire of
  dimension `(#B)^n`, and
* have the midpoint price rule available on the error tensor
  with the output mask in the lower right packet.

This only involves two size estimates. No bounds are needed on
the dimensions of intermediate restrictions etc.
-/

public section

namespace OAI.NumberTheory.ABC.DigitTransport.Cost.Data
open OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Tensor Filter

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

theorem select_residue (hd : d.Decodable)
    {H : ColdPrice K} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 K) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H r.red L F ∧
      Nat.card X * Nat.card (Fin σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card ((Fin σ.n → r.B) × d.DN × (Fin σ.N × d.DN) × (Fin σ.n → r.V) × d.PlusN) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := σ.N * (Nat.card d.D ^ σ.n)^2 * Nat.card d.PlusN
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  obtain ⟨R, hR⟩ := recov r.red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p, hp, r, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ σ.n * Nat.card r.V ^ σ.n) := by
        simp only [DN, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^σ.n * (p ^ e)^σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

end OAI.NumberTheory.ABC.DigitTransport.Cost.Data
