module

public import RatioScale
import Mathlib.Tactic.LinearCombination

/-! The free scaling parameters give either a dimension-only constant
or the binary entropy at the actual rank fraction. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} {m e : ℝ}

def cost (r d : ℕ) (a b : ℝ) : ℝ :=
  r/2 * log (r * (exp (2*a) + exp (2*b))) - d*a - ((r:ℝ)-d)*b

def entropy (r d : ℕ) : ℝ :=
  r*log r - d*log d - ((r:ℝ)-d)*log ((r:ℝ)-d)

lemma cost_zero (r d : ℕ) (hr : 0 < r) :
    cost r d 0 0 = r/2 * (log r + log 2) := by
  simp only [cost,mul_zero,exp_zero,one_add_one_eq_two,sub_zero]
  rw [log_mul (by positivity) (by norm_num)]

lemma cost_entropy {r : ℕ} (h₁ : 0 < d) (h₂ : d < r) :
    cost r d (log d/2) (log ((r:ℝ)-d)/2) =
       (r*log r + entropy r d)/2 := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (h₁.trans h₂)
  have he : 0 < (r:ℝ)-d := sub_pos.mpr (Nat.cast_lt.mpr h₂)
  rw [cost,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log (by positivity),exp_log he,
    add_sub_cancel,log_mul hr.ne' hr.ne',entropy]
  ring

theorem arch_log (X Y : Matrix n n ℂ) (hy : Y.rank ≤ d) (hd : d ≤ Fintype.card n)
    (hr : 0 < Fintype.card n) (hx : X.det ≠ 0)
    (hX : ∀ i j, ‖X i j‖ ≤ exp m) (hR : ∀ i j, ‖(X-Y) i j‖ ≤ exp e)
    (a b : ℝ) :
    log ‖X.det‖ ≤ d*m + ((Fintype.card n:ℝ)-d)*e + cost (Fintype.card n) d a b := by
  obtain ⟨O,S,hS,hO⟩ := choose_rotation Y hy hd
  obtain ⟨hn,hs⟩ := scale_log O X hx S (a-m) (b-e)
  have he := gram_log (by positivity) _ hn (energy_scale X Y S O hO hX hR a b)
  rw [hs,hS] at he
  unfold cost
  linarith only [he]

#print axioms arch_log
#print axioms cost_entropy
end ABCHeight.Ratio
