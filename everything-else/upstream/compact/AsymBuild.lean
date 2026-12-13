module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import AsymSize
public import AsymGain
public import DigitTransport.Criterion
import all OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all DigitTransport.Rational.Deduction
import DigitTransport.Bounds

/-!
Transfer to the one-target criterion with asymmetric quotas.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Asym

open ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open ABC.Rational Probes ABC.Effective.Rational ABC.DigitTransport.Rational
open Real
open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)


theorem build (cert : CertInput) (C : Setup) {m : ℕ} (hm : 1000 ≤ m) (hs : C.s = m^2)
    (hu : C.ε = 1/(m:ℝ)) (hw : 2*C.ε ≤ 1/2) (hτ : C.τ ≤ C.ε) (bad : deficit C) :
    Nonempty (Example C.toParams ℚ) := by
  obtain ⟨R⟩ := exists_record C.param C.t
  let F := digitForm R.c
  obtain ⟨z, target, label, cong, cheap⟩ := C.labels R
  let M (i : C.Label) := probe F C.ε C.T C.J (z i)
  have goodM : GoodProbe (C.σ.zeta * C.height none) (C.height none) (M none) := by
    have h : C.height none = C.T * C.t.H := by rw [← C.target]; rfl
    unfold M
    rw [h, target]
    exact good C R hw bad
  have fit := fits (P := C.param) F (K_rough R.c)
    C.pos.le hw C.jet_lower C.jet_upper C.digit_square_le_degree
  have wd : card C.param.Axis ≤ C.Q := ((axis_count C).le.trans (axis_le_width C.s C.k))
  have hT : C.s^3 + 2 ≤ C.T := by
    refine le_trans ?_ C.length_bound_le_degree
    have h3 := C.s3
    gcongr
    omega
  refine from_integers C.toParams z M wd
    (C.log_dimension_bound Fintype.card_pos fit.row)
    (C.log_dimension_bound Fintype.card_pos fit.col) ?_ ?_
    cheap cong (fun ℓ => congruent F (cong ℓ) C.ε C.T C.J)
    ?_ ?_ goodM.2.1
    (cert hu hm hs hT C.ρpos.le C.ρle (C.sρ.le.trans hτ) F z label
      ((axis_le C.param).trans C.digit_square_le_degree))
  · refine fit.aspect.trans (add_le_add ?_ le_rfl)
    change (card C.param.Axis : ℝ) ^ 2 ≤ (C.Q ^ 2 : ℕ)
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr wd) 2
  · intro j
    rw [target, C.target]
    exact small_digits R C.encode_step j
  · intro i l h r c c'
    unfold M
    rw [probe_apply, probe_apply]
    split
    · next hr => rw [ite_eq_right (hr.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]
  · rintro (_ | ℓ)
    · exact goodM.1
    · exact cheap_probe C C.pos.le hw R.c _ (cheap ℓ)

end ABCHeight.Asym
