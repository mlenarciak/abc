import Attainable

/-!
# Linking the finite range and the shifted grid

There are two schedules. Midpoints use `base = N - 2` and left
endpoints use `base = 2*N - 2`.
-/

noncomputable section

open Finset
open ABCHeight.Descent.Tangent

namespace ABCHeight.Descent.Check

structure Plan (v : Profile) (k N base : ℕ) (f δ D B Ω : ℝ) : Prop where
  size : 4 ≤ N
  fraction : f = 1/(N:ℝ)
  mode : δ = 0 ∨ δ = 1
  origin : (v.twiceOrigin:ℝ)/2/4 ≤ Ω
  pitch : f*(base+2) = 1+δ
  bound : base + 2 ≤ 2*N
  costs : TopCost v k f δ D B

variable {v : Profile} {k N base r : ℕ} {f δ D B Ω : ℝ}

theorem Plan.shift_data (p : Plan v k N base f δ D B Ω) (hr : base < r) :
    let h := shift base f r
    0 < h ∧ h < r ∧ 2 ≤ r ∧ ((r/2:ℕ):ℝ) ≤ r-h ∧
      (r:ℝ)+2 ≤ (N:ℝ)*(2+h) ∧ h = (r+2)*f - 1 - δ := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast p.size
  have hp : (0:ℝ) < N := by linarith
  have hf : 0 < f := by rw [p.fraction]; positivity
  have hu : f ≤ 1/4 := by rw [p.fraction]; exact one_div_le_one_div_of_le (by norm_num) hn
  have he : N*f = 1 := by rw [p.fraction, mul_div_cancel₀ _ hp.ne']
  have hd : 0 ≤ δ ∧ δ ≤ 1 := by rcases p.mode with h | h <;> rw [h] <;> norm_num
  have hb : (base:ℝ) < r := by exact_mod_cast hr
  have hh : 2 ≤ base := by
    have hc : (2:ℝ) ≤ base := by
      linarith only [p.pitch, hd.1,
        mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (base:ℝ)+2)]
    exact_mod_cast hc
  have hx : shift base f r ≤ (r:ℝ)/4 := by
    unfold shift
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hb.le),
      Nat.cast_nonneg (α := ℝ) base]
  have h0 : 0 < shift base f r := mul_pos hf (sub_pos.mpr hb)
  refine ⟨h0, by linarith, by omega, ?_, ?_, ?_⟩
  · have hc : (2:ℝ) * ((r/2:ℕ):ℝ) ≤ r := by exact_mod_cast (show 2*(r/2) ≤ r by omega)
    linarith
  · unfold shift
    rw [mul_add, ← mul_assoc, he]
    have hy : (base:ℝ)+2 ≤ 2*N := by exact_mod_cast p.bound
    linarith
  · unfold shift
    linarith only [p.pitch]

end ABCHeight.Descent.Check
