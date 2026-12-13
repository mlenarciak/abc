import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
The fourth power Fejér minorant for simultaneous signed approximation.

The single-coordinate kernel has coefficients f obtained by convolving
two tents. Its second difference is pointwise bounded by 16 f / M².
The multivariate kernel therefore has nonnegative Fourier coefficients.
The final lemma records the weighted distance forced by positivity.
-/

namespace ResonanceMinorant
open Finset
noncomputable section

def tent (M : ℕ) (h : ℤ) : ℝ := ((max ((M:ℤ)-|h|) 0 : ℤ) : ℝ)

def support (M : ℕ) := Finset.Icc (-(M:ℤ)) M

def convolution (M : ℕ) (h : ℤ) :=
  ∑ j ∈ support M, tent M j * tent M (h-j)

def coeff (M : ℕ) (h : ℤ) := convolution M h / (M:ℝ)^4

lemma tent_nonneg (M : ℕ) (h : ℤ) : 0 ≤ tent M h := by
  unfold tent
  exact_mod_cast le_max_right _ _

lemma coeff_nonneg (M : ℕ) (h : ℤ) : 0 ≤ coeff M h := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _)

lemma tent_even (M : ℕ) (h : ℤ) : tent M (-h) = tent M h := by simp [tent]

lemma convolution_even (M : ℕ) (h : ℤ) :
    convolution M (-h) = convolution M h := by
  unfold convolution
  apply sum_bij fun j _ => -j
  · intro j hj
    simp [support] at *
    omega
  · intro _ _ _ _ he
    omega
  · intro j hj
    exact ⟨-j,by simp [support] at *; omega,by omega⟩
  · intro j _
    rw [show -h - j = -(h - -j) by omega, tent_even, tent_even]

lemma second_tent (M : ℕ) (h : ℤ) :
    2 * tent M h - tent M (h+1) - tent M (h-1) ≤
      if h = 0 then (2:ℝ) else 0 := by
  split <;> unfold tent <;> norm_cast <;> simp only [abs_eq_max_neg] <;> omega

lemma second_conv (M : ℕ) (h : ℤ) :
    2 * convolution M h - convolution M (h+1) - convolution M (h-1)
      ≤ 2 * tent M h := by
  calc
    _ = ∑ j ∈ support M,
        tent M j * (2 * tent M (h-j) - tent M (h-j+1) - tent M (h-j-1)) := by
      unfold convolution
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [show h+1-j=h-j+1 by omega, show h-1-j=h-j-1 by omega]
      ring
    _ ≤ ∑ j ∈ support M, if j=h then 2 * tent M h else 0 := by
      apply sum_le_sum
      intro j _
      have hx := mul_le_mul_of_nonneg_left (second_tent M (h-j)) (tent_nonneg M j)
      by_cases e : j=h
      · subst j
        simpa [mul_comm] using hx
      · simpa [e,sub_ne_zero.mpr (Ne.symm e)] using hx
    _ ≤ _ := by
      rw [sum_ite_eq']
      split <;> linarith [tent_nonneg M h]

lemma subset_conv (M : ℕ) (h : ℤ) :
    ∑ j ∈ range (M/2+1), tent M j * tent M (h-j) ≤ convolution M h := by
  let s := (range (M/2+1)).image (fun j : ℕ => (j:ℤ))
  have hs : s ⊆ support M := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simp [support]
    simp at hi
    omega
  calc
    _ = ∑ j ∈ s, tent M j * tent M (h-j) := by
      unfold s
      rw [sum_image]
      intro _ _ _ _ he
      simpa using he
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs
      fun _ _ _ => mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _)

lemma lower_pos (M : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    (M:ℝ)^2 * tent M h ≤ 8 * convolution M h := by
  have hc : (M : ℝ) ≤ 2 * (((M/2+1 : ℕ):ℝ)) := by
    exact_mod_cast (show M ≤ 2 * (M/2+1) by omega)
  have he : ∑ _j ∈ range (M/2+1), (M:ℝ) * tent M h ≤
      ∑ j ∈ range (M/2+1), (2 * tent M j) * (2 * tent M (h-j)) := by
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    have hu : (M:ℝ) ≤ 2 * tent M j := by
      unfold tent
      exact_mod_cast (show (M:ℤ) ≤ 2 * max ((M:ℤ)-|(j:ℤ)|) 0 by
        simp only [abs_eq_max_neg]
        omega)
    have hv : tent M h ≤ 2 * tent M (h-j) := by
      unfold tent
      norm_cast
      simp only [abs_eq_max_neg]
      omega
    exact mul_le_mul hu hv (tent_nonneg _ _) ((Nat.cast_nonneg _).trans hu)
  simp only [sum_const,card_range,nsmul_eq_mul] at he
  have he' : ((M/2+1 : ℕ):ℝ) * ((M:ℝ) * tent M h) ≤
      4 * (∑ j ∈ range (M/2+1), tent M j * tent M (h-j)) := by
    refine he.trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  linarith [mul_le_mul_of_nonneg_right hc
    (mul_nonneg (Nat.cast_nonneg M) (tent_nonneg M h)), subset_conv M h]
lemma lower (M : ℕ) (h : ℤ) :
    (M:ℝ)^2 * tent M h ≤ 8 * convolution M h := by
  by_cases hh : 0 ≤ h
  · exact lower_pos M h hh
  simpa only [convolution_even,tent_even] using lower_pos M (-h) (by omega)

lemma second_coeff (M : ℕ) (h : ℤ) :
    (M:ℝ)^2 * (2 * coeff M h - coeff M (h+1) - coeff M (h-1))
      ≤ 16 * coeff M h := by
  unfold coeff
  rw [← mul_div_assoc, ← sub_div, ← sub_div, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (second_conv M h) (sq_nonneg (M:ℝ)), lower M h]

lemma zero_coeff (M : ℕ) (hM : 0 < M) :
    1 / (8 * (M:ℝ)) ≤ coeff M 0 := by
  unfold coeff
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := lower M 0
  have ht : tent M 0 = (M:ℝ) := by simp [tent]
  rw [ht] at he
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg M : 0 ≤ (M:ℝ))]

variable {ι : Type*} [DecidableEq ι]

def minorantCoeff (M : ι → ℕ) (s : Finset ι) (ρ : ι → ℝ) (h : ι → ℤ) : ℝ :=
  (∏ i ∈ s, coeff (M i) (h i)) - (1:ℝ) / 64 *
    ∑ i ∈ s, ρ i * (M i : ℝ)^2 *
      (2 * coeff (M i) (h i) - coeff (M i) (h i+1) - coeff (M i) (h i-1)) *
      ∏ j ∈ s.erase i, coeff (M j) (h j)

/-- Each coordinate may have its own bandwidth. -/
theorem minorant_bound (M : ι → ℕ) (s : Finset ι) (ρ : ι → ℝ) (h : ι → ℤ)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hs : ∑ i ∈ s, ρ i ≤ 1) :
    3 / 4 * (∏ i ∈ s, coeff (M i) (h i)) ≤ minorantCoeff M s ρ h := by
  let F : ι → ℝ := fun i => coeff (M i) (h i)
  have he :
      (∑ i ∈ s, ρ i * (M i : ℝ)^2 *
        (2 * F i - coeff (M i) (h i+1) - coeff (M i) (h i-1)) *
        ∏ j ∈ s.erase i, F j) ≤ 16 * (∏ i ∈ s, F i) := by
    calc
      _ ≤ ∑ i ∈ s, ρ i * (16 * (∏ j ∈ s, F j)) := by
        apply sum_le_sum
        intro i hi
        rw [← mul_prod_erase s F hi]
        have hv := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (second_coeff (M i) (h i)) (hρ i hi))
          (prod_nonneg (s:=s.erase i) (f:=F) fun _ _ => coeff_nonneg _ _)
        unfold F at *
        linarith
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left
          (mul_nonneg (by norm_num) (prod_nonneg fun _ _ => coeff_nonneg _ _)) hs
  unfold minorantCoeff
  unfold F at he
  linarith

theorem minorant_nonneg (M : ι → ℕ) (s : Finset ι) (ρ : ι → ℝ) (h : ι → ℤ)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hs : ∑ i ∈ s, ρ i ≤ 1) :
    0 ≤ minorantCoeff M s ρ h :=
  le_trans (mul_nonneg (by norm_num) (prod_nonneg fun _ _ => coeff_nonneg _ _))
    (minorant_bound M s ρ h hρ hs)

theorem minorant_zero (M : ι → ℕ) (s : Finset ι) (ρ : ι → ℝ)
    (hM : ∀ i ∈ s, 0 < M i) (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hs : ∑ i ∈ s, ρ i ≤ 1) :
    3 / 4 * (∏ i ∈ s, 1 / (8 * (M i:ℝ))) ≤ minorantCoeff M s ρ (fun _ => 0) := by
  apply le_trans _ (minorant_bound M s ρ _ hρ hs)
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => by positivity) (fun i hi => zero_coeff (M i) (hM i hi)))
    (by norm_num)

lemma single_sine_bound (M x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    4 * M * x ≤ M^2 / 4 * Real.sin (Real.pi*x)^2 + 4 := by
  have he : 2 * x ≤ Real.sin (Real.pi*x) := by
    have hu := Real.mul_le_sin
      (mul_nonneg Real.pi_pos.le hx) (show Real.pi*x ≤ Real.pi/2 from by
        linarith [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le])
    rwa [show 2 / Real.pi * (Real.pi*x) = 2*x by field_simp] at hu
  have hv := pow_le_pow_left₀ (show 0 ≤ 2*x by positivity) he 2
  linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg M), sq_nonneg (M*x-2)]

omit [DecidableEq ι] in
theorem distance_of_positive (M : ι → ℕ) (s : Finset ι) (ρ x : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hs : ∑ i ∈ s, ρ i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1/2)
    (hp : 0 < 1 - (1:ℝ) / 16 * ∑ i ∈ s,
      ρ i * (M i:ℝ)^2 * Real.sin (Real.pi*x i)^2) :
    ∑ i ∈ s, ρ i * (M i:ℝ) * x i < 2 := by
  have he : 4 * (∑ i ∈ s, ρ i * (M i:ℝ) * x i) ≤
      (1:ℝ) / 4 * (∑ i ∈ s, ρ i * (M i:ℝ)^2 * Real.sin (Real.pi*x i)^2) +
      4 * ∑ i ∈ s, ρ i := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_left
      (single_sine_bound (M i) (x i) (hx i hi).1 (hx i hi).2) (hρ i hi)]
  linarith

end
end ResonanceMinorant

#print axioms ResonanceMinorant.minorant_nonneg
#print axioms ResonanceMinorant.minorant_zero
#print axioms ResonanceMinorant.distance_of_positive
