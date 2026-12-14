import ABCHeight.Descent.Family

/-!
# Tangent descent for the least coefficient after division

Removing the specified factors from the leading amplitude coefficient,
then setting z to zero, leaves a polynomial in the remaining slots.
The proof cancels factors in the polynomial ring before specialization.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {K R : Type*} [CommRing K] [CommRing R]

theorem drop_invariant [IsDomain R] (P : MP ℕ K) (f : K →+* R)
    (k n b : ℕ) (B : K) {Q : Polynomial (MP ℕ K)}
    (eq : family (peak (k+·) P) = X^b*(X-C (MvPolynomial.C B))^n*Q)
    (x : ℕ → R) (a c : R) :
    MvPolynomial.eval₂Hom f (fun i => x i + if i=0 then a else if i=1 then c else 0)
      (Q.coeff 0) = MvPolynomial.eval₂Hom f x (Q.coeff 0) := by
  let y (i : ℕ) := C (x i) + increment X (C a) (C c) i
  have he : install f y (family (peak (k+·) P)) =
      install f (fun i => C (x i)) (family (peak (k+·) P)) := by
    rw [install_family,install_family]
    exact peak_regular k P (C.comp f) (C a) (C c) (fun i => C (x i))
  rw [eq,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    map_sub,map_sub,install_X,install_X,install_const,install_const] at he
  have ht := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero b X_ne_zero)
    (pow_ne_zero n (X_sub_C_ne_zero (f B)))) he
  have hd := congrArg (eval 0) ht
  rw [install_zero,install_zero] at hd
  simpa only [y, eval_add, eval_C, eval_increment_zero] using hd

def clearTwo : MP ℕ K →+* MP ℕ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if i < 2 then 0 else MvPolynomial.X i)

lemma clearTwo_rename (A : MP ℕ K) (h : clearTwo A = A) :
    MvPolynomial.rename (2+·) (MvPolynomial.rename (·-2) A) = A := by
  let t (i : ℕ) := 2+(i-2)
  have he : (MvPolynomial.rename t).toRingHom.comp
      (clearTwo (K:=K)) = clearTwo := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [clearTwo]
    by_cases hi : i ≤ 1
    · simp [clearTwo,hi]
    have ht : t i = i := by unfold t; omega
    simp [clearTwo,hi,ht]
  rw [MvPolynomial.rename_rename, ← h]
  exact DFunLike.congr_fun he A

lemma drop_two [IsDomain K] (P : MP ℕ K) (k n b : ℕ) (B : K)
    {Q : Polynomial (MP ℕ K)}
    (eq : family (peak (k+·) P) = X^b*(X-C (MvPolynomial.C B))^n*Q) :
    MvPolynomial.rename (2+·) (MvPolynomial.rename (·-2) (Q.coeff 0)) = Q.coeff 0 := by
  apply clearTwo_rename
  have hd := drop_invariant P MvPolynomial.C k n b B eq
    MvPolynomial.X (-MvPolynomial.X 0) (-MvPolynomial.X 1)
  have he : (fun i : ℕ => MvPolynomial.X i +
      if i=0 then -MvPolynomial.X 0 else if i=1 then -MvPolynomial.X 1 else (0 : MP ℕ K)) =
      fun i => if i < 2 then 0 else MvPolynomial.X i := by
    funext i
    match i with
    | 0 | 1 | _+2 => simp
  rw [he] at hd
  simpa [clearTwo] using hd

end ABCHeight.Descent.Tangent
