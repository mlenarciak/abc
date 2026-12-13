module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import AsymArch
public import DigitTransport.Criterion
import all OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all DigitTransport.Rational.Deduction
import DigitTransport.Bounds

/-!
Row, column and aspect bounds for the asymmetric probe.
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


/-- The probe estimate needed for a cheap label. -/
lemma cheap_probe (C : Setup) {u : ℝ} (hd : 0 ≤ u) (hw : 2*u ≤ 1 / 2)
    (c : C.param.Code) (y : C.param.Axis → ℤ)
    (hy : ∀ j, |(y j : ℝ)| ≤ exp (C.X ^ 5))
    (i : Fin 3) (r j) :
    |(probe (digitForm c) u C.T C.J y i r j : ℝ)| ≤
      exp (3 * (C.T * C.X ^ 995)) := by
  have hx : 0 ≤ C.X ^ 5 := pow_nonneg C.X_pos.le _
  refine (probe_bound (digitForm c) hd (NeZero.pos _) hx
    (fun b => (hy b).trans (le_add_of_nonneg_right zero_le_one)) i
    (norm_g c i) r j).trans (exp_le_exp.mpr ?_)
  have tiny : 3 ≤ C.X ^ 5 :=
    (by linarith only [C.X_big] : 3 ≤ C.X).trans (le_self_pow₀ C.one_le_X (by decide))
  have hμ : (digitForm c).mu (2*u) i + 2 ≤ C.X := by
    have hu : (digitForm c).K + (3 : ℝ) ≤ C.X := by
      refine le_trans ?_ (C.power (by decide : 2 ≤ 10000))
      exact_mod_cast K_rough c
    exact (add_le_add (mu_le (digitForm c) hw i)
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
  row : Fintype.card (Rows F δ T J) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis J) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (Rows F δ T J)) ≤
    (card P.Axis : ℝ)^2 + Real.log (Fintype.card (Mon P.Axis J))

private lemma L_hi (hK : F.K + 3 ≤ P.k ^ 2) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1/2) (hT : P.k ^ 2 ≤ T) (ℓ) :
    width F δ T J ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := degree_budget (J := J) F hd (T_pos P hT) ℓ
  calc
    _ ≤ (F.mu (2*δ) ℓ + 3) * T := by
      linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) (F.degH (charge δ ℓ) (nominal T ℓ) J ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le F hd' ℓ) _).trans
        (by exact_mod_cast hK)

private lemma ratio (hK : F.K + 3 ≤ P.k ^ 2) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1/2) (hl : T ≤ P.k * (J + 1)) (hT : P.k ^ 2 ≤ T) :
    card (Rows F δ T J) ≤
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

lemma fits (hK : F.K + 3 ≤ P.k ^ 2) (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1/2) (hl : T ≤ P.k * (J + 1)) (hu : J ≤ T)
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


theorem axis_count (C : Setup) : card C.param.Axis ≤ axisCount C.s C.k := by
  have hE : C.param.E ≤ 3 * C.s := by
    change ⌈3/(1/C.W)⌉₊ ≤ 3 * C.s
    rw [one_div, div_inv_eq_mul, Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left C.W_hi (by norm_num)
  simp only [Param.Axis,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  change 3 * (C.param.E * (C.k + 1)) + 1 ≤ _
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hE)) 1).trans ?_
  unfold axisCount
  exact le_of_eq (by ring)

end ABCHeight.Asym
