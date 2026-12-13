module

public import RatioRotation
import Mathlib.Tactic.LinearCombination

/-! Scale the two sets of columns independently after the rotation. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

def scale (S : Finset n) (x y : ℝ) : n → ℂ :=
  fun i => if i ∈ S then ↑(exp x) else ↑(exp y)

lemma scale_log (O : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ)
    (hx : X.det ≠ 0) (S : Finset n) (x y : ℝ) :
    let C := X * (O:Matrix n n ℂ) * diagonal (scale S x y)
    C.det ≠ 0 ∧ log ‖C.det‖ = log ‖X.det‖ + S.card*x +
      ((Fintype.card n:ℝ)-S.card)*y := by
  intro C
  have hn (i : n) (_ : i ∈ (univ:Finset n)) : scale S x y i ≠ 0 := by
    unfold scale
    split <;> simp
  have ho : (O:Matrix n n ℂ).det ≠ 0 := norm_ne_zero_iff.mp
    (by rw [unitary_det]; exact one_ne_zero)
  have hp := prod_ne_zero_iff.mpr hn
  dsimp only [C]
  rw [det_mul,det_mul,det_diagonal]
  refine ⟨mul_ne_zero (mul_ne_zero hx ho) hp,?_⟩
  rw [norm_mul,norm_mul,unitary_det,mul_one,log_mul (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr hp),norm_prod,log_prod (fun i hi => norm_ne_zero_iff.mpr (hn i hi))]
  rw [← sum_add_sum_compl S]
  have h₁ : ∑ i ∈ S, log ‖scale S x y i‖ = S.card*x := by
    calc
      _ = ∑ _i ∈ S, x := sum_congr rfl fun i hi => by
        simp [scale,hi]
      _ = _ := by simp
  have h₂ : ∑ i ∈ Sᶜ, log ‖scale S x y i‖ = Sᶜ.card*y := by
    calc
      _ = ∑ _i ∈ Sᶜ, y := sum_congr rfl fun i hi => by
        simp [scale,mem_compl.mp hi]
      _ = _ := by simp
  rw [h₁,h₂,card_compl,Nat.cast_sub (card_le_univ _)]
  ring

lemma scaled_column (X : Matrix n n ℂ) (S : Finset n) (m e a b : ℝ)
    (i j : n) (hj : j ∈ S) :
    ‖(X * diagonal (scale S (a-m) (b-e))) i j‖^2 = ‖X i j‖^2*(exp (a-m))^2 := by
  rw [mul_diagonal,scale,ite_eq_left hj,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_pow]

lemma energy_scale {m e : ℝ} (X Y : Matrix n n ℂ) (S : Finset n)
    (O : Matrix.unitaryGroup n ℂ) (hO : ∀ j ∉ S, ∀ i, (Y * (O:Matrix n n ℂ)) i j = 0)
    (hX : ∀ i j, ‖X i j‖ ≤ exp m) (hR : ∀ i j, ‖(X-Y) i j‖ ≤ exp e)
    (a b : ℝ) :
    energy (X * (O:Matrix n n ℂ) * diagonal (scale S (a-m) (b-e))) ≤
      (Fintype.card n:ℝ) * (Fintype.card n * (exp (2*a) + exp (2*b))) := by
  let U := (O:Matrix n n ℂ)
  have ht :
      energy (X * U * diagonal (scale S (a-m) (b-e))) ≤
      energy (X * U)*(exp (a-m))^2 + energy ((X-Y)*U)*(exp (b-e))^2 := by
    unfold energy
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hj : j ∈ S
    · rw [scaled_column _ _ _ _ _ _ _ _ hj]
      exact le_add_of_nonneg_right (by positivity)
    · rw [sub_mul,Matrix.sub_apply,hO j hj i,sub_zero,mul_diagonal,scale,
        ite_eq_right hj,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_pow]
      exact le_add_of_nonneg_left (by positivity)
  rw [energy_unitary X O,energy_unitary (X-Y) O] at ht
  refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_right (energy_le X hX) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (energy_le (X-Y) hR) (sq_nonneg _))).trans_eq ?_)
  rw [mul_assoc ((Fintype.card n:ℝ)^2) _ _,← mul_pow (exp m),← exp_add,
    mul_assoc ((Fintype.card n:ℝ)^2) ((exp e)^2) _,← mul_pow (exp e),← exp_add (x:=e),
    show m + (a-m)=a by ring,show e + (b-e)=b by ring,two_mul a,two_mul b,exp_add,exp_add]
  ring

#print axioms energy_scale
end ABCHeight.Ratio
