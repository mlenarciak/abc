module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import WideCert
public import WideProbe
public import DigitTransport.Criterion
import all OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all DigitTransport.Rational.Deduction
import DigitTransport.Bounds

/-!
One-target transfer with separate allowance and quota parameters from a restored line certificate and an explicit
logarithmic deficit. Only the two required numerical loss budgets enter.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open ABC.Rational Probes ABC.Effective.Rational ABC.DigitTransport.Rational
open Real
open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

namespace Wide

/-- The probe estimate needed for a cheap label. -/
lemma cheap_probe (C : Setup) {w δ : ℝ} (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1 / 2)
    (c : C.param.Code) (y : C.param.Axis → ℤ)
    (hy : ∀ j, |(y j : ℝ)| ≤ exp (C.X ^ 5))
    (i : Fin 3) (r j) :
    |((pad (digitForm c) w δ).S δ C.T C.J y i r j : ℝ)| ≤
      exp (3 * (C.T * C.X ^ 995)) := by
  have hx : 0 ≤ C.X ^ 5 := pow_nonneg C.X_pos.le _
  refine (abs_S_le (pad (digitForm c) w δ) hd (NeZero.pos _) hx
    (fun b => (hy b).trans (le_add_of_nonneg_right zero_le_one)) i
    (norm_g c i) r j).trans (exp_le_exp.mpr ?_)
  have tiny : 3 ≤ C.X ^ 5 :=
    (by linarith only [C.X_big] : 3 ≤ C.X).trans (le_self_pow₀ C.one_le_X (by decide))
  have hμ : (pad (digitForm c) w δ).mu δ i + 2 ≤ C.X := by
    have hu : (pad (digitForm c) w δ).K + (3 : ℝ) ≤ C.X := by
      refine le_trans ?_ (C.power (by decide : 2 ≤ 10000))
      exact_mod_cast rough c hd hdw hw
    exact (add_le_add (mu_le (pad (digitForm c) w δ) (hdw.trans hw) i)
      (by norm_num : (2 : ℝ) ≤ 3)).trans hu
  rw [mul_comm (C.T : ℝ), ← mul_assoc 3]
  apply mul_le_mul_of_nonneg_right _ C.T_pos.le
  calc
    _ ≤ (3 * C.X ^ 5) * C.X :=
      mul_le_mul_of_nonneg (by linarith only [tiny]) hμ (by positivity) C.X_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ C.one_le_X (by decide))
        (by norm_num)

variable {P : Param} (F : Form P.Axis P.E) {T J : ℕ} {δ : ℝ}

structure Fits (P : Param) (F : Form P.Axis P.E) (δ : ℝ) (T J : ℕ) : Prop where
  row : Fintype.card (F.Row δ T J) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis J) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row δ T J)) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis J))

private lemma L_hi (hK : F.K + 3 ≤ P.k ^ 2) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hT : P.k ^ 2 ≤ T) (ℓ) :
    F.L δ T J ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := Probes.budget (J := J) F hd (T_pos P hT) ℓ
  calc
    _ ≤ (F.mu δ ℓ + 3) * T := by
      linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) (F.degH δ T J ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le F hd' ℓ) _).trans
        (by exact_mod_cast hK)

private lemma ratio (hK : F.K + 3 ≤ P.k ^ 2) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hl : T ≤ P.k * (J + 1)) (hT : P.k ^ 2 ≤ T) :
    card (F.Row δ T J) ≤
      P.k ^ (1 + 3 * card P.Axis) * card (Mon P.Axis J) := by
  rw [Fintype.card_sigma]
  have hk := k_bound P
  calc
    _ ≤ ∑ _ : Fin 3,
          (P.k ^ 3) ^ (card P.Axis) * card (Mon P.Axis J) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ, mul_assoc]
      exact (L_hi (J := J) F hK hd hd' hT ℓ).trans (Nat.mul_le_mul_left _ hl)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_add, pow_one, pow_mul, mul_assoc P.k]
      gcongr
      omega

open Real

lemma fits (hK : F.K + 3 ≤ P.k ^ 2) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hl : T ≤ P.k * (J + 1)) (hu : J ≤ T)
    (hT : P.k ^ 2 ≤ T) : Fits P F δ T J := by
  have hk := k_bound P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hd := axis_margin P
  have he : P.k ^ 3 ≤ P.k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col : card (Mon P.Axis J) ≤ T ^ (2 * card P.Axis) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have : 2 ≤ T := by omega
    nlinarith only [this, hu]
  have rat := ratio F hK hδ hδ' hl hT
  constructor
  · apply rat.trans
    calc
      _ ≤ T ^ (1 + 3 * card P.Axis) * T ^ (2 * card P.Axis) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'), log_pow]
    gcongr
    calc
      _ ≤ (1 + 3 * card P.Axis : ℕ) * (P.k : ℝ) := by
        gcongr; exact log_le_self hk'.le
      _ ≤ _ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))

end Wide

namespace Setup

theorem wideBuild (C : Setup) {α L : ℝ} (hn : Witness C.s C.T α L)
    (hbase : α * C.T + C.s * (L + C.ρ * C.T) ≤ 2 * C.d * C.T)
    (hwt : α / 4 * C.T + L ≤ C.w * C.T) (bad : C.wideDeficit) :
    Nonempty (Example C.toParams ℚ) := by
  obtain ⟨R⟩ := exists_record C.param C.t
  let F := Wide.pad (digitForm R.c) C.w C.d
  obtain ⟨z, target, label, cong, cheap⟩ := C.labels R
  let M (i : C.Label) := F.S C.d C.T C.J (z i)
  have good : GoodProbe (C.σ.zeta * C.height none) (C.height none) (M none) := by
    have h : C.height none = C.T * C.t.H := by rw [← C.target]; rfl
    unfold M
    rw [h, target]
    exact C.wideGood R bad
  have fits := Wide.fits (P := C.param) F (Wide.rough R.c C.dpos.le C.dw C.wle)
    C.dpos.le (C.dw.trans C.wle) C.jet_lower C.jet_upper
    C.digit_square_le_degree
  refine from_integers C.toParams z M ?_
    (C.log_dimension_bound Fintype.card_pos fits.row)
    (C.log_dimension_bound Fintype.card_pos fits.col) ?_ ?_
    cheap cong (fun ℓ => probe_mod F (cong ℓ) C.d C.T C.J)
    ?_ ?_ good.2.1
    (Wide.certify hn C.s3 C.ρpos.le C.ρle hbase hwt C.dpos.le C.dw C.wle
      (digitForm R.c) z label
      ((axis_le C.param).trans C.digit_square_le_degree))
  · refine (axis_le C.param).trans ?_
    change C.k ^ 2 ≤ C.k ^ 3
    exact pow_le_pow_right₀ (NeZero.pos C.k) (by decide)
  · refine fits.aspect.trans (add_le_add ?_ le_rfl)
    change (C.k : ℝ) ^ 5 ≤ (C.k ^ 6 : ℕ)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ C.one_le_k (by decide)
  · intro j
    rw [target, C.target]
    exact small_digits R C.encode_step j
  · intro i l h r c c'
    unfold M
    rw [Form.S_apply, Form.S_apply]
    split
    · next hr => rw [ite_eq_right (hr.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]
  · rintro (_ | ℓ)
    · exact good.1
    · exact Wide.cheap_probe C C.dpos.le C.dw C.wle R.c _ (cheap ℓ)

end Setup
end ABCHeight.Sharp
