import ABCHeight.Descent.LaurentPeak
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Tangent invariance of the actual leading amplitude coefficient

The coefficient ring K may already contain the base parameter B.
The option variable none represents z.  The outer univariate variable
is the amplitude.  No hypothesis about the size of the field enters
the proof, which is functorial in every commutative K-algebra.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial
open LaurentPolynomial (T)

abbrev MP (σ K : Type*) [CommRing K] := MvPolynomial σ K
abbrev ZP (σ K : Type*) [CommRing K] := MP (Option σ) K

variable {K R S σ : Type*} [CommRing K] [CommRing R] [CommRing S]

def point (z : R) (x : σ → R) : Option σ → R
  | none => z
  | some i => x i

def specialize (f : K →+* R) (z : R) (x : σ → R) : ZP σ K →+* R :=
  MvPolynomial.eval₂Hom f (point z x)

lemma carry (A : ZP σ K) (f : K →+* R) (z : R) (x : σ → R) (g : R →+* S) :
    g (specialize f z x A) = specialize (g.comp f) (g z) (fun i => g (x i)) A := by
  suffices g.comp (specialize f z x) =
      specialize (g.comp f) (g z) (fun i => g (x i)) by
    exact DFunLike.congr_fun this A
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [specialize]
  cases i <;> simp [specialize,point]

def amplitude (w : σ → ℕ) : MP σ K →+* Polynomial (ZP σ K) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun i =>
    C (MvPolynomial.X (some i)) + X * C (MvPolynomial.X none ^ w i)

def peak (w : σ → ℕ) (P : MP σ K) : ZP σ K :=
  (amplitude w P).coeff (amplitude w P).natDegree

lemma eval_amplitude (w : σ → ℕ) (P : MP σ K) (f : K →+* R) (z : R) (x : σ → R)
    (u : R) :
    eval₂RingHom (specialize f z x) u (amplitude w P) =
      MvPolynomial.eval₂Hom f (fun i => x i + u * z ^ w i) P := by
  suffices (eval₂RingHom (specialize f z x) u).comp (amplitude w) =
      MvPolynomial.eval₂Hom f (fun i => x i + u * z ^ w i) by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [amplitude,specialize]
  simp [amplitude,specialize,point,eval₂_pow]

lemma embed_eval_amplitude (w : σ → ℕ) (P : MP σ K) (f : K →+* R) (z : R)
    (x : σ → R) (g : R →+* S) (u : S) :
    eval₂RingHom (g.comp (specialize f z x)) u (amplitude w P) =
      MvPolynomial.eval₂Hom (g.comp f) (fun i => g (x i) + u * (g z) ^ w i) P := by
  rw [show g.comp (specialize f z x) = specialize (g.comp f) (g z) (fun i => g (x i))
    from RingHom.ext fun A => carry A f z x g, eval_amplitude]

lemma peak_nonzero (w : σ → ℕ) {P : MP σ K} (hn : P ≠ 0) : peak w P ≠ 0 := by
  have he := eval_amplitude w P (MvPolynomial.C : K →+* MP σ K)
    0 MvPolynomial.X 0
  have hz : amplitude w P ≠ 0 := by
    intro h
    simp [h] at he
    exact hn he.symm
  exact leadingCoeff_ne_zero.mpr hz

private lemma scaled_equal (x z a b : R) (n : ℕ) {Q : R[X]}
    (hq : (1 + C a * X) * (C z + C b * X)^n = C (z^n) + X*Q) :
    toLaurent (C x) + (toLaurent (1+C a*X)*T (-1)) * toLaurent (C z + C b*X)^n =
    toLaurent (C x + Q) + (toLaurent 1*T (-1)) * toLaurent (C z)^n := by
  rw [mul_right_comm _ (T _), ← map_pow, ← map_mul, hq, map_add,
      add_mul, map_mul, mul_right_comm (toLaurent X), toLaurent_X, ← LaurentPolynomial.T_add,
      show (1 : ℤ) + -1 = 0 by decide, LaurentPolynomial.T_zero, one_mul, map_pow, map_pow,
      map_add, map_one]
  ring

/-- Polynomial identity in the two independent translation parameters.
Set a=0 for the derivative direction or b=0 for the original direction. -/
theorem peak_invariant (w : σ → ℕ) (P : MP σ K) (f : K →+* R) (z a b : R) (x : σ → R) :
    specialize f z (fun i => x i + increment z a b (w i)) (peak w P) =
      specialize f z x (peak w P) := by
  choose Q hQ he using fun i => exists_increment z a b (w i)
  let g := specialize (C.comp f) (C z + C b * X) (fun i => C (x i))
  let g' := specialize (C.comp f) (C z) (fun i => C (x i) + Q i)
  have hc : eval₂RingHom (toLaurent.comp g) (toLaurent (1+C a*X) * T (-1)) (amplitude w P) =
      eval₂RingHom (toLaurent.comp g') (toLaurent 1 * T (-1)) (amplitude w P) := by
    unfold g g'
    rw [embed_eval_amplitude, embed_eval_amplitude]
    exact MvPolynomial.eval₂Hom_congr rfl (funext fun i => scaled_equal (x i) z a b _ (hQ i)) rfl
  have ht := top_eq (amplitude w P) le_rfl g g' (1+C a*X) 1 (by simp) (by simp) hc
  change evalRingHom 0 (g (peak w P)) = evalRingHom 0 (g' (peak w P)) at ht
  unfold g g' at ht
  rw [carry, carry, show (evalRingHom 0).comp (C.comp f) = f by ext; simp] at ht
  simpa only [coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero, he]
    using ht.symm

end ABCHeight.Descent.Tangent
