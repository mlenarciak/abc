module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import ShiftCert
public import BezoutLabels
public import BezoutCert
public import BezoutPadding
public import ShiftProbe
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

namespace ABCHeight.Shift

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
    |((pad (digitForm c) w δ).S δ C.U C.J y i r j : ℝ)| ≤
      exp (3 * (C.T * C.X ^ 995)) := by
  have hx : 0 ≤ C.X ^ 5 := pow_nonneg C.X_pos.le _
  refine (abs_S_le (pad (digitForm c) w δ) hd (Nat.cast_pos.mp C.Upos) hx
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
  apply mul_le_mul _ (Nat.cast_le.mpr C.UT) (Nat.cast_nonneg _) (by have := C.X_pos; positivity)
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
    (card P.Axis : ℝ)^2 + Real.log (Fintype.card (Mon P.Axis J))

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

private lemma axis_lower : 4 * P.k ≤ card P.Axis := by
  have h3 : 3 ≤ P.E := by
    have le : 3 ≤ (P.E:ℝ) :=
      le_trans ((le_div_iff₀ P.epos).mpr (by linarith only [P.ele]))
        (Nat.le_ceil _)
    exact_mod_cast le
  simp only [Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have z := Nat.mul_le_mul_right (P.k + 1) h3
  omega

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
        have ha := axis_lower (P := P)
        have u : 1 + 3 * card P.Axis ≤ 4 * card P.Axis := by omega
        calc
          _ ≤ 4 * card P.Axis * P.k := Nat.mul_le_mul_right _ u
          _ = card P.Axis * (4 * P.k) := by ring
          _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ ha

end Wide

namespace Setup

theorem axis_count (C : Setup) : card C.param.Axis ≤ axisCount C.s C.k := by
  have hE : C.param.E ≤ 3 * C.s := by
    change ⌈3/(1/C.accuracy)⌉₊ ≤ 3 * C.s
    rw [one_div, div_inv_eq_mul, Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left C.accuracy_hi (by norm_num)
  simp only [Param.Axis,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  change 3 * (C.param.E * (C.k + 1)) + 1 ≤ _
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hE)) 1).trans ?_
  unfold axisCount
  exact le_of_eq (by ring)

theorem wideBuild (C : Setup) (hn : Witness C.s C.T C.rate 6)
    (bad : C.wideDeficit) :
    Nonempty (Example C.toParams ℚ) := by
  obtain ⟨R,u,v,l,z,target,label,cong,cheap,hu,hv,hl,_,hlev,hl0⟩ := C.bezout_labels
  let F := Wide.pad (digitForm R.c) C.w C.d
  let M (i : C.Label) := F.S C.d C.U C.J (z i)
  have good : GoodProbe (C.σ.zeta * C.height none) (C.height none) (M none) := by
    have h : C.height none = C.T * C.t.H := by rw [← C.target]; rfl
    unfold M
    rw [h, target]
    exact C.wideGood R bad
  have fits := Wide.fits (P := C.param) F (Wide.rough R.c C.dpos.le C.dw C.wle)
    C.dpos.le (C.dw.trans C.wle) (C.UT.trans C.jet_lower) C.JU C.Ularge
  have hκ : (C.s:ℝ)+3 ≤ (C.s:ℝ)+3 := le_rfl
  have wd : card C.param.Axis ≤ C.Q := (C.axis_count.trans (axis_le_width C.s C.k))
  refine from_integers C.toParams z M wd
    (C.log_dimension_bound Fintype.card_pos (fits.row.trans (Nat.pow_le_pow_left C.UT _)))
    (C.log_dimension_bound Fintype.card_pos (fits.col.trans (Nat.pow_le_pow_left C.UT _))) ?_ ?_
    cheap cong (fun ℓ => probe_mod F (cong ℓ) C.d C.U C.J)
    ?_ ?_ good.2.1
    (ABCHeight.Units.certify hn hκ C.JU C.ρle C.nominal C.base_room C.weight_room C.dpos.le C.dw C.wle
      (digitForm R.c) u v l hu hv hl (C.cover_unit R C.ρ C.w C.fourρ C.w_exact) z label hlev hl0
      ((axis_le C.param).trans C.digit_square_le_degree))
  · refine fits.aspect.trans (add_le_add ?_ le_rfl)
    change (card C.param.Axis : ℝ) ^ 2 ≤ (C.Q ^ 2 : ℕ)
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr wd) 2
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
end ABCHeight.Shift
