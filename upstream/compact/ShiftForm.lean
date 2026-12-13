module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import OAI.NumberTheory.ABC.Rational.ProbesRecord
import Mathlib.Tactic.LinearCombination

/-!
Enlarge only the global degree allowance of a probe form. This separates
the loss on x-weight, w, from the smaller parameter d used in multiplicity
quotas. Polynomial factors, individual degree budgets and all label
evaluations stay unchanged.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Shift

open OAI.NumberTheory OAI.NumberTheory.ABC

open Real ABC.Rational Probes

namespace Wide
variable {σ : Type} {E : ℕ} (F : Form σ E) (w d : ℝ)

def extra : ℕ := ⌈(F.K : ℝ) * (w - d) / (1 / 2 + d)⌉₊

def pad : Form σ E :=
  { F with
    K := F.K + extra F w d
    bound := fun ℓ => (F.bound ℓ).trans (Nat.le_add_right _ _) }

variable {w d}

lemma extra_le (hd : 0 ≤ d) (hdw : d ≤ w) (hw : w ≤ 1 / 2) :
    extra F w d ≤ F.K := by
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul le_rfl
    (by linarith only [hd, hw]) (sub_nonneg.mpr hdw) (Nat.cast_nonneg _)

lemma first (hd : 0 ≤ d) (hdw : d ≤ w) (hw : w ≤ 1 / 2) :
    (pad F w d).mu d 0 ≤ F.mu d 0 + (F.K:ℝ)*(w-d) + 1 := by
  have hp : 0 < 1 / 2 + d := by positivity
  have hb : 0 ≤ (F.K : ℝ) * (w - d) / (1 / 2 + d) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hdw)) hp.le
  have h₂ : (extra F w d : ℝ) * (1 / 2 + d) ≤
      (F.K : ℝ) * (w - d) + (1 / 2 + d) := by
    have hu := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hb).le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hu
    exact hu
  rw [Form.mu, Form.mu, ite_eq_left rfl, ite_eq_left rfl]
  rw [show (pad F w d).K = F.K + extra F w d from rfl, Nat.cast_add,
    show (pad F w d).k 0 = F.k 0 from rfl]
  linear_combination h₂ + hdw + hw

lemma cover (hd : 0 ≤ d) (hdw : d ≤ w) (hw : w ≤ 1/2) (ℓ) :
    F.mu d ℓ + (F.K:ℝ)*(w-d) ≤ (pad F w d).mu d ℓ := by
  have h₁ : (F.K:ℝ) * (w - d) ≤ extra F w d * (1 / 2 + d) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have he : (pad F w d).K = F.K + extra F w d := rfl
  by_cases h : ℓ = 0
  · subst ℓ
    rw [Form.mu, Form.mu, ite_eq_left rfl, ite_eq_left rfl, he, Nat.cast_add,
      show (pad F w d).k 0 = F.k 0 from rfl]
    linear_combination h₁
  · rw [Form.mu, Form.mu, ite_eq_right h, ite_eq_right h, he, Nat.cast_add]
    have hbound : (F.K:ℝ) * (w-d) ≤ extra F w d := by
      exact h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (by linarith only [hdw,hw]))
    exact add_le_add le_rfl hbound

lemma rough {P : Param} (c : P.Code)
    (hd : 0 ≤ d) (hdw : d ≤ w) (hw : w ≤ 1 / 2) :
    (pad (digitForm c) w d).K + 3 ≤ P.k ^ 2 := by
  have hb : (digitForm c).K ≤ P.s ^ 2 * (P.k + 1) := by
    obtain ⟨ℓ, he⟩ := K_eq c
    rw [he]
    calc
      _ ≤ ∑ x : Fin P.E, powIdx x * (P.k + 1) :=
        Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (len_le c ℓ x))
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact sum_powIdx P
  change (digitForm c).K + extra (digitForm c) w d + 3 ≤ _
  have := extra_le (digitForm c) hd hdw hw
  have := rough_product P
  omega

end Wide
end ABCHeight.Shift
