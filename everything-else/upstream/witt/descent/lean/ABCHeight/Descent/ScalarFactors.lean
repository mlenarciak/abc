import ABCHeight.Descent.Packing

/-!
# Removing the univariate factors uniformly in every ordinary coefficient

All divisibility statements are over the original coefficient ring.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {K σ : Type*} [CommRing K]

lemma scalar_eval_poly (Q : Polynomial (MP σ K)) (c : K) :
    MvPolynomial.map (evalRingHom c) (extrude Q) = eval (MvPolynomial.C c) Q := by
  suffices (MvPolynomial.map (evalRingHom c)).comp extrude =
      (evalRingHom (MvPolynomial.C c) : Polynomial (MP σ K) →+* MP σ K) by
    exact DFunLike.congr_fun this Q
  apply Polynomial.ringHom_ext
  · intro A
    have hc : (evalRingHom c).comp C = RingHom.id K := by ext; simp
    rw [RingHom.comp_apply,extrude_C,MvPolynomial.map_map,hc]
    simp [MvPolynomial.map_eq_eval₂Hom_C_comp]
  simp [extrude_X]

lemma scalar_eval (Q : Polynomial (MP σ K)) (c : K) (d : σ →₀ ℕ) :
    (eval (MvPolynomial.C c) Q).coeff d = eval c (scalar d Q) := by
  rw [← scalar_eval_poly,MvPolynomial.coeff_map,extrude_coeff]
  rfl

lemma scalar_factor {A Q : Polynomial (MP σ K)} {b n : ℕ} {B : K}
    (h : A = X^b*(X-C (MvPolynomial.C B))^n*Q) (d : σ →₀ ℕ) :
    scalar d A = X^b*(X-C B)^n*scalar d Q := by
  rw [← extrude_coeff,h,map_mul,map_mul,map_pow,map_pow,map_sub,extrude_X,extrude_C,
    MvPolynomial.map_C,← map_sub,← map_pow,← map_pow,← map_mul,
    MvPolynomial.coeff_C_mul,extrude_coeff]

lemma base_coeff (A : K[X]) (b n : ℕ) (B : K) :
    (X^b*(X-C B)^n*A).coeff b = (-B)^n * A.coeff 0 := by
  rw [mul_assoc]
  have h := coeff_X_pow_mul ((X-C B)^n*A) b 0
  rw [zero_add,coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C,zero_sub,
    ← coeff_zero_eq_eval_zero] at h
  exact h

lemma diag_coeff (A : K[X]) (b n : ℕ) (B : K) :
    ((X^b*(X-C B)^n*A).comp (X+C B)).coeff n = B^b * eval B A := by
  rw [mul_comp,mul_comp,X_pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    mul_comm _ (X^n),mul_assoc]
  have h := coeff_X_pow_mul ((X+C B)^b*A.comp (X+C B)) n 0
  rw [zero_add,coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_comp,eval_add,eval_X,eval_C,
    zero_add] at h
  exact h

lemma unscale (A : K[X]) (b : ℕ) (a : K)
    (h : ∀ j, a ∣ (X^b*A).coeff j) :
    ∀ j, a ∣ A.coeff j := by
  intro j
  rw [← coeff_X_pow_mul A b j]
  exact h _

lemma unlinear (A : K[X]) (B a : K)
    (h : ∀ j, a ∣ ((X-C B)*A).coeff j) :
    ∀ j, a ∣ A.coeff j := by
  suffices ∀ m j : ℕ, A.natDegree < j+m → a ∣ A.coeff j by
    exact fun j => this (A.natDegree+1) j (by omega)
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
  | succ m ih =>
    intro j hj
    have he := h (j+1)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at he
    have hd := dvd_add he (dvd_mul_of_dvd_right (ih (j+1) (by omega)) B)
    rwa [sub_add_cancel] at hd

lemma unlinear_pow (A : K[X]) (B a : K) (n : ℕ)
    (h : ∀ j, a ∣ ((X-C B)^n*A).coeff j) :
    ∀ j, a ∣ A.coeff j := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (unlinear _ _ _ h)

lemma factor_dvd {A Q : Polynomial (MP σ K)} {b n : ℕ} {B : K}
    (h : A = X^b*(X-C (MvPolynomial.C B))^n*Q) {d : σ →₀ ℕ} {a : K}
    (ha : ∀ j, a ∣ (A.coeff j).coeff d) :
    ∀ j, a ∣ (Q.coeff j).coeff d := by
  simp_rw [← scalar_coeff] at ha ⊢
  rw [scalar_factor h,mul_assoc] at ha
  exact unlinear_pow _ _ _ _ (unscale _ _ _ ha)

lemma factor_eval_dvd {A Q : Polynomial (MP σ K)} {b n : ℕ} {B : K}
    (h : A = X^b*(X-C (MvPolynomial.C B))^n*Q) {d : σ →₀ ℕ} {a : K}
    (ha : ∀ j, a ∣ (A.coeff j).coeff d) (c : K) :
    a ∣ (eval (MvPolynomial.C c) Q).coeff d := by
  rw [scalar_eval,eval_eq_sum,sum_def]
  apply Finset.dvd_sum
  intro j _
  rw [scalar_coeff]
  exact dvd_mul_of_dvd_left (factor_dvd h ha j) _

end ABCHeight.Descent.Tangent
