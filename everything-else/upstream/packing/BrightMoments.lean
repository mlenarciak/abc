import Mathlib

/-!
# Finite product density moments

Orthogonality of centered statistics is proved by direct factorization
of Lebesgue integrals. This avoids an auxiliary probability space.
-/

noncomputable section
open Real MeasureTheory

namespace BrightABC

structure Density (p : ℝ → ℝ) : Prop where
  measurable : Measurable p
  nonneg : ∀ t, 0 ≤ p t
  integrable : Integrable p
  mass : (∫ t, p t) = 1

structure Centered (p z : ℝ → ℝ) : Prop where
  measurable : Measurable z
  first : Integrable (fun t => p t * z t)
  second : Integrable (fun t => p t * z t ^ 2)
  mean : (∫ t, p t * z t) = 0

def variance (p z : ℝ → ℝ) : ℝ := ∫ t, p t * z t ^ 2

variable {ι : Type} [Fintype ι] {p z : ℝ → ℝ}

def weight (p : ℝ → ℝ) (x : ι → ℝ) : ℝ := ∏ i, p (x i)

lemma Density.weight_nonneg (hp : Density p) (x : ι → ℝ) : 0 ≤ weight p x :=
  Finset.prod_nonneg fun i _ => hp.nonneg (x i)

lemma Density.weight_integrable (hp : Density p) :
    Integrable (weight (ι := ι) p) :=
  Integrable.fintype_prod (f := fun (_ : ι) => p)
    (μ := fun _ => MeasureTheory.volume) (fun _ => hp.integrable)

lemma Density.weight_mass (hp : Density p) :
    (∫ x : ι → ℝ, weight p x) = 1 := by
  unfold weight
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : ι) => p)]
  simp [hp.mass]

def covarianceTerm (p z : ℝ → ℝ) (i j : ι) (x : ι → ℝ) : ℝ :=
  weight p x * (z (x i) * z (x j))

def coordTerm [DecidableEq ι] (p z : ℝ → ℝ) (i j k : ι) (t : ℝ) : ℝ :=
  p t * (if k = i then z t else 1) * (if k = j then z t else 1)

lemma covariance_factor [DecidableEq ι] (p z : ℝ → ℝ) (i j : ι) :
    covarianceTerm p z i j = fun x => ∏ k, coordTerm p z i j k (x k) := by
  funext x
  unfold covarianceTerm coordTerm weight
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq']
  simp [mul_assoc]

lemma Centered.cov_integrable (hz : Centered p z) (hp : Density p) (i j : ι) :
    Integrable (covarianceTerm p z i j) := by
  classical
  rw [covariance_factor]
  apply Integrable.fintype_prod (f := coordTerm p z i j)
    (μ := fun _ => MeasureTheory.volume)
  intro k
  unfold coordTerm
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst k
    subst j
    simpa [sq, mul_assoc] using hz.second
  · subst k
    simpa [hj] using hz.first
  · subst k
    simpa [hi] using hz.first
  · simpa [hi, hj] using hp.integrable

lemma Centered.cov_integral [DecidableEq ι] (hz : Centered p z) (hp : Density p) (i j : ι) :
    (∫ x, covarianceTerm p z i j x) = if i = j then variance p z else 0 := by
  rw [covariance_factor, integral_fintype_prod_volume_eq_prod (coordTerm p z i j)]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [coordTerm, variance, sq, mul_assoc]
    intro k _ hk
    simp [coordTerm, hk, hp.mass]
  rw [ite_eq_right he]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coordTerm, he, hz.mean])

def squareTerm (p z : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  weight p x * (∑ i, z (x i)) ^ 2

lemma square_expand (p z : ℝ → ℝ) :
    squareTerm (ι := ι) p z = fun x => ∑ i, ∑ j, covarianceTerm p z i j x := by
  funext x
  unfold squareTerm covarianceTerm
  rw [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

lemma Centered.square_integrable (hz : Centered p z) (hp : Density p) :
    Integrable (squareTerm (ι := ι) p z) := by
  rw [square_expand]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hz.cov_integrable hp i j

lemma Centered.square_integral (hz : Centered p z) (hp : Density p) :
    (∫ x : ι → ℝ, squareTerm p z x) = Fintype.card ι * variance p z := by
  classical
  rw [square_expand, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hz.cov_integrable hp i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hz.cov_integrable hp _ j)]
  simp [hz.cov_integral hp]

end BrightABC
