module

/- Adapted from OpenAI's openai/math, revision 0a7d702, Apache-2.0.
   The probe degree is decoupled from two distinct sets of multiplicities. -/
public import QuadForm
public import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all OAI.NumberTheory.ABC.Rational.ProbesBounds
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement

@[expose] public section
noncomputable section

namespace ABCHeight.Quad

variable [WeakSide]

open OAI.NumberTheory OAI.NumberTheory.ABC ABC.Rational Probes ABC.Effective.Rational
open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {E T J : ℕ} {u : ℝ} {σ : Type}

lemma nominal_bound (ℓ : Fin 3) : (nominal T u ℓ : ℝ) ≤ 2*T := by
  have : nominal T u ℓ ≤ 2 * T := by
    unfold nominal
    split
    · exact (Nat.div_le_self ..).trans (by omega)
    · omega
  exact_mod_cast this

lemma quota_bound (hu : 0 ≤ u) (ℓ : Fin 3) (x : Fin E) :
    quota' (charge u ℓ) (nominal T u ℓ) J x ≤ powIdx x * T := by
  have hc := charge_nonneg hu ℓ
  refine (Nat.sub_le ..).trans (Nat.floor_le_of_le ?_)
  rw [Nat.cast_mul]
  have h : ((powIdx x:ℝ)-1)/2 - 2*charge u ℓ*powIdx x ≤ (powIdx x:ℝ)/2 := by
    linarith only [show 0 ≤ 2*charge u ℓ*powIdx x by positivity]
  calc
    _ ≤ (nominal T u ℓ : ℝ)*((powIdx x:ℝ)/2) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ ≤ 2*T*((powIdx x:ℝ)/2) := mul_le_mul_of_nonneg_right (nominal_bound (u:=u) ℓ) (by positivity)
    _ = _ := by ring

variable (F : Form σ E)

lemma degree_budget (hu : 0 ≤ u) (hT : 0 < T) (ℓ) :
    (F.degH (charge u ℓ) (nominal T u ℓ) J ℓ : ℝ) + width F u T J ℓ ≤
      (F.mu (rateLoss u) ℓ + 2) * T := by
  have hd : F.degH (charge u ℓ) (nominal T u ℓ) J ℓ ≤ F.k ℓ * T := by
    unfold Form.degH Form.k
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [mul_right_comm (powIdx x)]
    exact Nat.mul_le_mul_right _ (quota_bound hu ℓ x)
  have hd' : (F.degH (charge u ℓ) (nominal T u ℓ) J ℓ : ℝ) ≤ F.mu (rateLoss u) ℓ * T := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (k_le_mu F (rateLoss_pos hu) _) (by positivity)
  unfold width
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hd'),
    (Nat.one_le_cast (α := ℝ)).mpr hT]

lemma probe_bound (hu : 0 ≤ u) (hT : 0 < T)
    {w : ℝ} {z : σ → ℤ} (hw : 0 ≤ w) (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) (r c) :
    |(probe F u T J z ℓ r c : ℝ)| ≤
      exp (((w + 3) * (F.mu (rateLoss u) ℓ + 2)) * T) := by
  rcases r with ⟨ℓ', m⟩
  rw [← Int.norm_eq_abs, probe_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change ℓ' = ℓ at h
    subst ℓ'
    rw [mul_assoc (w + 3)]
    have hb := degree_budget (J := J) F hu hT ℓ
    refine (norm_coeff_le ..).trans (norm_translate hw hz _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      exact (norm_h F ℓ hg).trans (exp_le_exp.mpr
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb))
    · refine le_trans ?_ hb
      rw [← Nat.cast_add, Nat.cast_le]
      exact (totalDegree_mul ..).trans (add_le_add (degree_h F ℓ)
        ((totalDegree_monomial_le ..).trans m.le))

lemma congruent {m : ℕ} {y z : σ → ℤ}
    (h : ∀ j, (y j : ZMod m) = z j)
    (u : ℝ) (T J : ℕ) (i : Fin 3) (r c) :
    (probe F u T J y i r c : ZMod m) = probe F u T J z i r c := by
  rw [probe_apply, probe_apply, coeff_translate, coeff_translate]
  split
  · exact eval_mod _ h
  · rfl

end ABCHeight.Quad
