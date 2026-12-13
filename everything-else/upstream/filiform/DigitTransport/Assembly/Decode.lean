module

public import SharedPolar
public import FilSpec

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Assembly.Fit
public import OAI.NumberTheory.ABC.Decoder.Spec

/-!
# From the plan to decoding identities

These lemmas check the sizes of the packets and the applicability
of the decoder at any `q` with `γ n q = T`.
-/

public section

namespace OAI.NumberTheory.ABC.DigitTransport.Assembly
open Decoder Real Filter

variable {σ : Scale} {s T q : ℕ}

private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 102 := by
  have hS := σ.S_pos
  have h : σ.Cstar * σ.gamma ≤ 1 / 102 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * σ.gamma * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 102) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private theorem radius (f : Fits σ T q) :
    (σ.a + σ.beta * 1) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₂ : σ.a + σ.beta * 1 ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    have hw := σ.W_pos
    have hu : 0 < σ.precision := lt_min (mul_pos (by norm_num) hw) hS
    have hr : σ.precision ≤ 115 * σ.W := min_le_left ..
    calc
      _ ≤ 1 / (4 * (115 * σ.W)) * (1 / (104 * σ.S)) := by
        field_simp
        nlinarith [σ.hS, σ.W_hi, mul_le_mul_of_nonneg_right σ.hS hS.le]
      _ ≤ _ := by gcongr
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le

/-- Given a fixed input matrix with the sign-moment bounds, for every
sufficiently large prime we can decode any family of probes possessing
certificates. -/
theorem masked_decode (polar : Polar.Shared.SharedPolar) [NeZero s]
    (hs : 100 ≤ s) (hq : s^3 ≤ q) (f : Fits σ T q)
    {X : Type} [Fintype X] {A : Fin σ.n → X → ℤ}
    (mom : Polar.Moments A)
    (P : PacketSys (ABCHeight.Filiform.Mask s))
    (robust : ∀ (p : ℕ) [Fact p.Prime], s ≤ p → (P p).MaskRobust σ.a q)
    {M : Type} (mask : M → ABCHeight.Filiform.Mask s) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
      {L Alt Row Col : Type} [Fintype Row] [DecidableEq Col]
      (z : L → X → ℤ)
      {probe : L → Alt → Matrix Row Col (ZMod p)} {first : Alt},
      (∀ target, HasCert (fun i x => (z i x : Witt.W p s (ZMod p))) probe first target
          (σ.Cstar * T * (p : ℝ) ^ (s - 1)) (σ.rho * T * (p : ℝ) ^ (s - 1))) →
      HasDecode σ.beta probe first (P p).π
        (fun i j m => (P p).F (mask m * ABCHeight.Filiform.center s (∑ x, A j x * z i x))) := by
  filter_upwards [polar mom hs hq, eventually_ge_atTop s] with p hp hsp
  intro inst _ _ _ _ _ _ _ _ _ cert target m
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  exact robust p hsp (u := 1) (by positivity) (by exact_mod_cast (show 1 ≤ s by omega)) pol cert (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (degree f) (by positivity))
    σ.beta_pos.le
    (mul_le_mul_of_nonneg_right (radius f) (by positivity))
    target (mask ∘ m)

theorem packet_aspect [NeZero s] (hs : (s : ℝ) ≤ σ.S)
    {p : ℕ} [Fact p.Prime] {P : Packet (ABCHeight.Filiform.Mask s) p}
    (strong : P.MaskStrong σ.a q) :
    log (Fintype.card P.V) ≤ σ.S^2 * packetScale σ.S / 25000000 + log (Fintype.card P.B) := by
  have hV : 0 < (Fintype.card P.V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB : 0 < (Fintype.card P.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS := σ.S_pos
  have ha := σ.a_pos
  have := packetScale_pos σ.S
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have bound : log (8 * (s : ℝ)^2 / σ.a) ≤ packetScale σ.S / 25000000 := by
    calc
      _ ≤ log (σ.S^10) := by
        apply log_le_log (by positivity)
        rw [div_eq_mul_one_div, σ.inv_a]
        have h6 : 2000000 * σ.S^2 ≤ σ.S^3 := by
          rw [pow_succ' σ.S 2]
          exact mul_le_mul_of_nonneg_right ((by norm_num : (2000000:ℝ) ≤ 10^10).trans σ.hS) (by positivity)
        calc
          _ ≤ 8 * σ.S^2 * σ.S^3 := by gcongr
          _ = 8 * σ.S^5 := by ring
          _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
      _ = 10 * log σ.S := by rw [log_pow]; norm_num
      _ ≤ _ := packetScale_budget σ.S
  apply le_trans (log_le_log hV strong.dim)
  rw [log_mul (by positivity) hB.ne', log_pow, Nat.cast_pow]
  gcongr
  calc
    _ ≤ (s : ℝ)^2 * (packetScale σ.S / 25000000) := by
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ σ.S^2 * (packetScale σ.S / 25000000) := by gcongr
    _ = _ := by ring

theorem packet_size [NeZero s] {P : PacketSys (ABCHeight.Filiform.Mask s)} (strong : P.MaskStrong σ.a q) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Fintype.card (P p).V ≤ p^e := by
  use (s + 1) * s^3
  filter_upwards [eventually_ge_atTop (4 * s^2 * q + 1)] with p hp
  intro inst
  apply (strong p).pop.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p s]
  calc
    _ ≤ (4 * s^2 * q + 1) * p^s := by
      rw [add_mul, one_mul]
      gcongr
      exact one_le_pow₀ (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ hp

end OAI.NumberTheory.ABC.DigitTransport.Assembly
