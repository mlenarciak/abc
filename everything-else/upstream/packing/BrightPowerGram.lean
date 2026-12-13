import BrightRankin

/-!
# An elementary positive semidefinite comparison between tensor powers

Let p_a(x) run through the ordered monomials of degree k+1. The
features x_i p_a(x) and ∂_i p_a(x) have three explicit Gram kernels.
Projecting one off the other proves positivity of
t^(k+2) - ((k+1)/(n+k)) t^k on the unit sphere.
-/

noncomputable section
open Real MeasureTheory Filter Topology
open scoped MatrixOrder

namespace BrightABC.Sphere

variable {I W : Type} [Fintype I] [Fintype W]

def dot (x y : I → ℝ) : ℝ := ∑ i, x i * y i

lemma dot_comm (x y : I → ℝ) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def word (k : ℕ) (x : I → ℝ) (a : Fin k → I) : ℝ :=
  ∏ j, x (a j)

lemma dot_pow (k : ℕ) (x y : I → ℝ) :
    ∑ a, word k x a * word k y a = dot x y ^ k := by
  have hh := Fintype.prod_sum (κ := fun _ : Fin k => I)
    (fun _ i => x i * y i)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_mul_distrib, word, dot] using hh.symm

section
variable [DecidableEq I]

def move (x : I → ℝ) (i : I) (t : ℝ) (j : I) := x j + t * (if j = i then 1 else 0)

def grad (k : ℕ) (x : I → ℝ) (i : I) (a : Fin k → I) : ℝ :=
  deriv (fun t => word k (move x i t) a) 0

omit [Fintype I] in
lemma deriv_word (k : ℕ) (x : I → ℝ) (i : I) (a : Fin k → I) :
    HasDerivAt (fun t => word k (move x i t) a) (grad k x i a) 0 := by
  apply DifferentiableAt.hasDerivAt
  unfold word move
  fun_prop

lemma dot_move (x y : I → ℝ) (i : I) (t : ℝ) :
    dot (move x i t) y = dot x y + t * y i := by
  simp [dot, move, add_mul, Finset.sum_add_distrib, ite_mul]

lemma dot_move_right (x y : I → ℝ) (i : I) (t : ℝ) :
    dot x (move y i t) = dot x y + t * x i := by
  rw [dot_comm, dot_move, dot_comm y x]

lemma grad_word (k : ℕ) (x y : I → ℝ) (i : I) :
    ∑ a, grad (k + 1) x i a * word (k + 1) y a =
      ((k : ℝ) + 1) * dot x y ^ k * y i := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (deriv_word (k + 1) x i a).mul_const (word (k + 1) y a))
  simp_rw [dot_pow, dot_move] at h
  have hh := ((hasDerivAt_const (0 : ℝ) (dot x y)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (y i))).pow (k + 1)
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.add_apply,
    zero_mul, one_mul, add_zero, zero_add] using h.unique hh

lemma grad_grad (k : ℕ) (x y : I → ℝ) (i : I) :
    ∑ a, grad (k + 1) x i a * grad (k + 1) y i a =
      ((k : ℝ) + 1) * (dot x y ^ k +
        (k : ℝ) * dot x y ^ (k - 1) * (x i * y i)) := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (deriv_word (k + 1) y i a).const_mul (grad (k + 1) x i a))
  simp_rw [grad_word, dot_move_right, show ∀ t, move y i t i = y i + t by simp [move]] at h
  have ha := ((hasDerivAt_const (0 : ℝ) (dot x y)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (x i))).pow k
  have hb := (hasDerivAt_const (0 : ℝ) (y i)).add (hasDerivAt_id' (0 : ℝ))
  have he := h.unique ((ha.const_mul ((k : ℝ) + 1)).mul hb)
  simp only [Pi.add_apply, Pi.pow_apply, zero_mul, one_mul, add_zero, zero_add] at he
  rw [he]
  ring

lemma sum_grad_word (k : ℕ) (x y : I → ℝ) (hy : dot y y = 1) :
    (∑ i, ∑ a, grad (k + 1) x i a * (y i * word (k + 1) y a)) =
      ((k : ℝ) + 1) * dot x y ^ k := by
  have he (i : I) (a : Fin (k + 1) → I) :
      grad (k + 1) x i a * (y i * word (k + 1) y a) =
      grad (k + 1) x i a * word (k + 1) y a * y i := by ring
  simp_rw [he, ← Finset.sum_mul, grad_word, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← dot, hy, mul_one]

lemma sum_grad_grad (k : ℕ) (x y : I → ℝ) :
    (∑ i, ∑ a, grad (k + 1) x i a * grad (k + 1) y i a) =
      ((k : ℝ) + 1) * (Fintype.card I + (k : ℝ)) * dot x y ^ k := by
  have hk : (k : ℝ) * dot x y ^ (k - 1) * dot x y = k * dot x y ^ k := by
    cases k with
    | zero => simp
    | succ k => simp [pow_succ, mul_assoc]
  simp_rw [grad_grad]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← dot, hk]
  ring

omit [DecidableEq I] in
lemma sum_word_word (k : ℕ) (x y : I → ℝ) :
    (∑ i, ∑ a, (x i * word (k + 1) x a) * (y i * word (k + 1) y a)) =
      dot x y ^ (k + 2) := by
  have he (i : I) (a : Fin (k + 1) → I) :
      (x i * word (k + 1) x a) * (y i * word (k + 1) y a) =
      x i * y i * (word (k + 1) x a * word (k + 1) y a) := by ring
  simp_rw [he, ← Finset.mul_sum, dot_pow]
  rw [← Finset.sum_mul, ← dot, pow_succ _ (k + 1), mul_comm]

def residual (k : ℕ) (x : I → ℝ) (i : I) (a : Fin (k + 1) → I) :=
  x i * word (k + 1) x a -
    (Fintype.card I + (k : ℝ))⁻¹ * grad (k + 1) x i a

lemma sum_residual (k : ℕ) (x y : I → ℝ) (hx : dot x x = 1) (hy : dot y y = 1)
    (hn : 0 < (Fintype.card I : ℝ)) :
    (∑ i, ∑ a, residual k x i a * residual k y i a) =
      dot x y ^ (k + 2) - ((k : ℝ) + 1) / (Fintype.card I + (k : ℝ)) * dot x y ^ k := by
  have he (u v p q c : ℝ) : (u - c * p) * (v - c * q) =
      (u * v - c * (p * v)) - c * (q * u) + c ^ 2 * (p * q) := by ring
  unfold residual
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  rw [sum_word_word, sum_grad_word k x y hy, sum_grad_word k y x hx,
    sum_grad_grad, dot_comm y x]
  field_simp
  ring

end

theorem powers (u : W → I → ℝ) (k : ℕ) :
    (Matrix.of fun x y => dot (u x) (u y) ^ k).PosSemidef := by
  classical
  have h : (∑ a, Matrix.vecMulVec (fun x => word k (u x) a)
      (star (fun x => word k (u x) a))).PosSemidef :=
    Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _
  convert h using 1
  ext x y
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, dot_pow]

theorem power_gap (u : W → I → ℝ) (hu : ∀ x, dot (u x) (u x) = 1)
    (hn : 0 < (Fintype.card I : ℝ)) (k : ℕ) :
    (Matrix.of fun x y => dot (u x) (u y) ^ (k + 2) -
      ((k : ℝ) + 1) / (Fintype.card I + (k : ℝ)) * dot (u x) (u y) ^ k).PosSemidef := by
  classical
  have h : (∑ i, ∑ a, Matrix.vecMulVec (fun x => residual k (u x) i a)
      (star (fun x => residual k (u x) i a))).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ =>
      Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _
  convert h using 1
  ext x y
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, sum_residual k (u x) (u y) (hu x) (hu y) hn]

end BrightABC.Sphere
