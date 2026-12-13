import PowerMass
import WeightedEffective

/-! Applying the concentration estimate to the actual quartic endpoint. -/
namespace ABCHeight.Powers
open Real WeightedABC

theorem quartic {H ε τ : ℝ} (g : Grant H ε τ) (he : 0 < ε) (hu : ε ≤ 1/8)
    {r s : ℕ} (hrs : Allowed r s) {δ : ℝ}
    (budget : (109/40 + 109/400*δ)*ε + τ ≤ δ/8)
    (hex : W r s ≤ (r:ℝ)^(4-δ)) :
    8*log r < H := by
  obtain ⟨hs,h,hcop,ho,hp,_⟩ := hrs
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans h)
  by_contra! hbig
  have hL : H ≤ log (r^8 : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    exact hbig
  have hR := ordered_powers g he hu (by decide : 0 < 8) hs h hcop hL (η := δ/8)
    (by push_cast; linarith only [budget])
  have hr : 0 < ((UniqueFactorizationMonoid.radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos _)
  have hc := Real.log_le_log hr ((odd_radical hs h ho hp).trans
    (mul_le_mul_of_nonneg_left hex (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hr0] at hc
  rw [Nat.radical_eq_prod_primeFactors] at hc
  rw [Nat.cast_pow, Real.log_pow] at hR
  unfold OAI.NumberTheory.ABC.radical at hR
  simp only [Nat.cast_ofNat, id_eq] at hc hR
  exact hR.not_ge (hc.trans (by ring_nf; exact le_rfl))

theorem quartic_at_one_sixteenth {H τ : ℝ}
    (g : Grant H (1/352) τ) (hu : τ ≤ 1/1000000)
    {r s : ℕ} (hrs : Allowed r s) (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < H := by
  exact quartic g (by norm_num) (by norm_num) hrs (by linarith) hex

#print axioms quartic
#print axioms quartic_at_one_sixteenth
end ABCHeight.Powers
