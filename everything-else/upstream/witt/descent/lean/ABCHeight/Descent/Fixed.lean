import ABCHeight.Descent.Transverse
import ABCHeight.Descent.Quotient
import ABCHeight.Descent.Collect

/-!
# Tangent identities after removing the two scalar factors

Cancellation takes place in an auxiliary polynomial ring before
evaluating at any scalar node, including either root of the factor.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

universe u v
variable {K : Type u} {σ : Type v} [CommRing K]

def FixedAt (w : σ → ℕ) (z : K) (A : MP σ K) : Prop :=
  ∀ ⦃R : Type (max u v)⦄ [CommRing R] [IsDomain R] (f : K →+* R) (a b : R) (x : σ → R),
    MvPolynomial.eval₂Hom f (fun i => x i + increment (f z) a b (w i)) A =
      MvPolynomial.eval₂Hom f x A

lemma carry_plain {R S : Type*} [CommRing R] [CommRing S] (A : MP σ K)
    (f : K →+* R) (x : σ → R) (g : R →+* S) :
    g (MvPolynomial.eval₂Hom f x A) =
      MvPolynomial.eval₂Hom (g.comp f) (fun i => g (x i)) A := by
  suffices g.comp (MvPolynomial.eval₂Hom f x) =
      MvPolynomial.eval₂Hom (g.comp f) (fun i => g (x i)) by
    exact DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext <;> simp

lemma FixedAt.map {w : σ → ℕ} {z : K} {A : MP σ K} (h : FixedAt w z A)
    {L : Type u} [CommRing L] (g : K →+* L) :
    FixedAt w (g z) (MvPolynomial.map g A) := by
  intro R _ _ f a b x
  rw [MvPolynomial.map_eq_eval₂Hom_C_comp,carry_plain,carry_plain]
  have hc : ∀ y : σ → R, (MvPolynomial.eval₂Hom f y).comp
      (MvPolynomial.C.comp g) = f.comp g := by intro y; ext; simp
  simp only [hc,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_X]
  exact h (f.comp g) a b x

lemma install_evaluate {R : Type*} [CommRing R] (Q : Polynomial (MP σ K))
    (f : K[X] →+* R) (x : σ → R[X]) :
    eval (f X) (install (f.comp C) x Q) =
       MvPolynomial.eval₂Hom f (fun i => eval (f X) (x i)) (extrude Q) := by
  suffices (evalRingHom (f X)).comp (install (f.comp C) x) =
      (MvPolynomial.eval₂Hom f (fun i => eval (f X) (x i))).comp extrude by
    exact DFunLike.congr_fun this Q
  apply Polynomial.ringHom_ext
  · intro A
    rw [RingHom.comp_apply,RingHom.comp_apply,extrude_C,MvPolynomial.map_eq_eval₂Hom_C_comp]
    simp only [install,coe_eval₂RingHom,eval₂_C]
    rw [carry_plain,carry_plain]
    have hi : (evalRingHom (f X)).comp (C.comp (f.comp C)) = f.comp C := by ext; simp
    rw [hi]
    have hj : (MvPolynomial.eval₂Hom f (fun i => eval (f X) (x i))).comp
        (MvPolynomial.C.comp C) = f.comp C := by ext; simp
    simp [hj]
  simp [install_X,extrude_X]

theorem quotient_fixed {w : σ → ℕ} {P : MP σ K} {B : K}
    {b n : ℕ} {Q : Polynomial (MP σ K)}
    (he : family (peak w P) = X^b*(X-C (MvPolynomial.C B))^n*Q) :
    FixedAt w X (extrude Q) := by
  intro R _ _ f a c x
  let y (i : σ) := C (x i)+increment X (C a) (C c) (w i)
  let g := f.comp C
  have hh : install g y (family (peak w P)) =
      install g (fun i => C (x i)) (family (peak w P)) := by
    rw [install_family,install_family]
    exact peak_invariant _ _ _ _ (C a) (C c) (fun i => C (x i))
  rw [he,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    map_sub,map_sub,install_X,install_X,install_const,install_const] at hh
  have ht := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero b X_ne_zero)
    (pow_ne_zero n (X_sub_C_ne_zero (g B)))) hh
  have hd := congrArg (eval (f X)) ht
  unfold g at hd
  rw [install_evaluate,install_evaluate] at hd
  simpa only [y,increment,eval_add,eval_C,eval_mul,eval_pow,eval_X,eval_natCast] using hd

end ABCHeight.Descent.Tangent
