import GaussianPellTower
import Mathlib.Data.Int.LeastGreatest

/-!
Two distinct numbers 1+169·841^n cannot have the same squarefree part.
We descend to the least positive solution of the negative Pell equation
over the given integer radicand. The odd Lucas obstruction is imported
from GaussianPellTower and includes the case of initial exponent zero.
-/
namespace PellQuotient
open GaussianPellTower

private def solution (m x : ℤ) : Prop :=
  0 < x ∧ ∃ y : ℤ, 0 < y ∧ m*y^2 = x^2+1

private theorem cmp {u v : ℤ} (h : u^2 < v^2) (hv : 0 ≤ v) : u < v := by
  by_contra! hbad
  exact h.not_ge (pow_le_pow_left₀ hv hbad 2)

private theorem step {m A B x y : ℤ}
    (hm : 1 < m) (ha : 0 < A) (hb : 0 < B) (hx : A < x) (hy : 0 < y)
    (hAB : m*B^2 = A^2+1) (hxy : m*y^2 = x^2+1)
    (least : ∀ a : ℤ, solution m a → A ≤ a) :
    ∃ z w : ℤ, 0 < z ∧ z < x ∧ 0 < w ∧ m*w^2 = z^2+1 ∧
       m*B*y-A*x = 2*A*z + (m*B*w-A*z) ∧ x = 2*A*(m*B*y-A*x)+z := by
  have hm0 : 0 < m := by omega
  have hx0 : 0 < x := by omega
  have E : (m*B*y)^2 = (A^2+1)*(x^2+1) := by
    rw [← hAB,← hxy]
    ring
  have u : 0 < m*B*y-A*x := by
    apply sub_pos.mpr
    apply cmp _ (by positivity)
    linarith only [E,sq_nonneg A,sq_nonneg x]
  let z := x-2*A*(m*B*y-A*x)
  let w := 2*B*(m*B*y-A*x)-y
  have hz : -A < z := by
    have H : 2*A*(m*B*y) < (2*A^2+1)*x+A := by
      apply cmp _ (by positivity)
      have V : 0 < (x-A)*(x+4*A^3+3*A) := by
        have : 0 < x-A := sub_pos.mpr hx
        positivity
      linarith only [V, congrArg (fun r : ℤ => 4*A^2*r) E]
    unfold z
    linarith only [H]
  have hw : 0 < w := by
    have H : 2*A*B*x < (2*A^2+1)*y := by
      apply cmp _ (by positivity)
      have V : 0 < y^2+4*A^2*B^2 := by positivity
      have I : ((2*A^2+1)*y)^2 - (2*A*B*x)^2 = y^2+4*A^2*B^2 := by
        linear_combination 4*A^2 * B^2 * hxy - 4*A^2*y^2 * hAB
      linarith only [V,I]
    unfold w
    linarith only [H, congrArg (fun r : ℤ => 2*r*y) hAB]
  have F : m*w^2 = z^2+1 := by
    unfold z w
    linear_combination hxy + 4*(m*B*y-A*x)^2 * hAB
  have hp : 0 < z := by
    by_contra! h
    rcases h.lt_or_eq with hneg|hzero
    · have hsol : solution m (-z) := ⟨neg_pos.mpr hneg, w, hw, by rw [neg_sq]; exact F⟩
      have := least (-z) hsol
      omega
    · have hv : 1 ≤ w^2 := by nlinarith only [show 1 ≤ w by omega]
      rw [hzero] at F
      linarith only [mul_le_mul_of_nonneg_left hv hm0.le,F,hm]
  have hs : z < x := sub_lt_self _ (mul_pos (by positivity) u)
  refine ⟨z,w,hp,hs,hw,F,?_,?_⟩
  · unfold z w
    linear_combination -2*(m*B*y-A*x) * hAB
  · unfold z
    ring

private theorem representation {m A B : ℤ}
    (hm : 1 < m) (ha : 0 < A) (hb : 0 < B) (hAB : m*B^2 = A^2+1)
    (least : ∀ a : ℤ, solution m a → A ≤ a)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hxy : m*y^2 = x^2+1) :
    ∃ k : ℕ, lucasL (2*A) (2*k) = 2*(m*B*y-A*x) ∧
        lucasL (2*A) (2*k+1) = 2*x := by
  induction e : x.toNat using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    rcases (least x ⟨hx,y,hy,hxy⟩).eq_or_lt with he|hl
    · have hyy : y^2 = B^2 := by
        apply mul_left_cancel₀ (show m ≠ 0 by omega)
        rw [hxy,hAB,he]
      have hby : y = B := by nlinarith only [hyy,hb,hy]
      refine ⟨0,?_,?_⟩
      · change 2 = 2*(m*B*y-A*x)
        rw [hby,← he]
        linear_combination -2*hAB
      · change 2*A = 2*x
        rw [he]
    obtain ⟨z,w,hz,hs,hw,F,E,V⟩ := step hm ha hb hl hy hAB hxy least
    obtain ⟨k,heven,hodd⟩ := ih z.toNat (by omega) z w hz hw F rfl
    have hu : lucasL (2*A) (2*(k+1)) = 2*(m*B*y-A*x) := by
      rw [show 2*(k+1) = 2*k+2 by omega,lucasL,heven,hodd]
      linarith only [E]
    refine ⟨k+1,hu,?_⟩
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega]
    rw [lucasL,hodd]
    rw [show 2*(k+1) = 2*k+1+1 by omega] at hu
    rw [hu]
    linarith only [V]

/-- The benchmark coordinate is the smallest positive coordinate of
norm minus one over the given integer radicand. -/
theorem no_smaller_x {m y z x : ℤ} {n : ℕ} (hm : 0 < m)
    (hy : 0 < y) (hz : 0 < z) (hn : 0 < n) (hx : 0 < x)
    (hlt : x < 13*29^n) (hf : m*y^2 = 1+169*841^n)
    (hs : m*z^2 = 1+x^2) : False := by
  have hm1 : 1 < m := by
    by_contra! h
    have hu : m = 1 := by omega
    rw [hu,one_mul] at hs
    have hxz : x < z := cmp (by linarith only [hs]) hz.le
    have hv := pow_le_pow_left₀ (show 0 ≤ x+1 by omega) (show x+1 ≤ z by omega) 2
    linarith only [hv,hx,hs]
  have hsol : solution m x := ⟨hx,z,hz,by linarith only [hs]⟩
  obtain ⟨A, ⟨ha,B,hb,hAB⟩, least⟩ :=
    Int.exists_least_of_bdd (P := solution m)
      ⟨0,fun _ h => h.1.le⟩ ⟨x,hsol⟩
  have ha' := (least x hsol).trans_lt hlt
  have E : m*y^2 = (13*29^n)^2+1 := by
    rw [hf,mul_pow,← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
    ring
  obtain ⟨k,_,ht⟩ := representation hm1 ha hb hAB least
    (13*29^n) y (by positivity) hy E
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at ht
    change 2*A = 2*(13*29^n) at ht
    linarith only [ht,ha']
  exact lucasL_odd_ne_benchmark k n hk hn (2*A) (by omega)
    (by rw [ht]; ring)

theorem no_same_radicand {m y z : ℤ} {r n : ℕ}
    (hm : 0 < m) (hy : 0 < y) (hz : 0 < z)
    (hrn : r < n) (hn : m*y^2 = 1+169*841^n)
    (hr : m*z^2 = 1+169*841^r) : False := by
  apply no_smaller_x (x := 13*29^r) hm hy hz (by omega : 0 < n)
    (by positivity) _ hn
  · rw [hr,mul_pow,← pow_mul,Nat.mul_comm r 2,pow_mul]
    norm_num
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hrn) (by norm_num)

#print axioms no_smaller_x
#print axioms no_same_radicand

end PellQuotient
