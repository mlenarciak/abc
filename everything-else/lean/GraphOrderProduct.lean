import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar Taylor span in simultaneous-order-product.tex.
L is one p-adic linear form evaluated on the columns.
-/
namespace GraphOrderProduct

open Finset Matrix

section Rank
variable {ι J C K : Type*} [Field K] [Fintype J] [Fintype C]

private theorem monomial_fiber (u R : ℕ) (g : Fin u → Fin (R+1) → K)
    (v : Fin (u+R) → K) (ix : Fin u → Fin (R+1) → Fin (u+R)) :
    (∑ i, ∑ j, g i j * v (ix i j)) =
      ∑ z, (∑ i, ∑ j, if ix i j = z then g i j else 0) * v z := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_ite_eq]

theorem one_linear_rank (n : J → ℕ) (R : ℕ)
    (L : C → K) (U : J → C → K)
    (a : (i : ι) → (j : J) → Fin (n j) → Fin (R+1) → K)
    (M : Matrix ι C K)
    (h : ∀ i c, M i c =
      ∑ j, ∑ u : Fin (n j), ∑ v : Fin (R+1),
        a i j u v * (U j c * L c ^ (u.val+v.val))) :
    M.rank ≤ (∑ j, n j) + Fintype.card J * R := by
  let ix (j : J) (u : Fin (n j)) (v : Fin (R+1)) : Fin (n j+R) :=
    ⟨u.val+v.val, Nat.add_lt_add_of_lt_of_le u.isLt (Nat.le_of_lt_succ v.isLt)⟩
  let A : Matrix ι (Σ j : J, Fin (n j + R)) K :=
    fun i z => ∑ u : Fin (n z.1), ∑ v : Fin (R+1),
       if ix z.1 u v = z.2 then a i z.1 u v else 0
  let B : Matrix (Σ j : J, Fin (n j+R)) C K :=
    fun z c => U z.1 c * L c ^ z.2.val
  have he : M = A * B := by
    ext i c
    rw [h, Matrix.mul_apply,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    exact monomial_fiber (n j) R (a i j)
      (fun z => U j c * L c ^ z.val) (ix j)
  rw [he]
  refine (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans ?_)
  rw [Fintype.card_sigma]
  simp [Finset.sum_add_distrib]

end Rank

/-- Good primes retain at least half the total logarithmic mass.
Bad primes lose this much from the logarithm of the determinant. -/
theorem good_mass (P L bad : ℝ) (hL : 0 < L)
    (hbad : 2*bad*L ≤ P*L) : P/2 ≤ P-bad := by
  have he : 2*bad ≤ P := le_of_mul_le_mul_right hbad hL
  linarith

/-- Deep coordinates after taking a saturated integral basis. -/
theorem deep (m e a A t l : ℕ) (ha : 1 ≤ a)
    (hA : m*a ≤ A) (ht : 2*t ≤ m*e) (h : e*A ≤ t+l) :
    e*(m*a) ≤ 2*l := by
  have h₁ := Nat.mul_le_mul_left e hA
  have h₂ := Nat.mul_le_mul_right (m*e) ha
  nlinarith only [h₁,h₂,ht,h]

/-- Each unit of the multi-index in the deep coordinates saves the
corresponding weight even after charging one valuation per factorial
factor. Here lm bounds the logarithm order and f the factorial order. -/
theorem deep_term (m e a lm f r : ℕ) (h : e*(m*a) ≤ 2*lm)
    (hm : 4 ≤ m) (he : 1 ≤ e) (ha : 1 ≤ a) (hf : f ≤ r) :
    e*(m*a)*r + 4*f ≤ 4*lm*r := by
  have h₁ : 4 ≤ e*(m*a) := by
    have hh := Nat.mul_le_mul_left m ha
    have hh' := Nat.mul_le_mul_right (m*a) he
    nlinarith
  have ht := Nat.mul_le_mul_right r h
  have hs := Nat.mul_le_mul_right r h₁
  nlinarith only [ht,hs,hf]

/-- The factor 2 here majorizes exp(1/32) in the limit. -/
theorem rank_limit (m : ℝ) (hm : 16 ≤ m) :
    2*(1+m/32) < m/2 := by linarith

/-- The low scalar logarithm at two has order at least 2, compensating
for the maximal factorial valuation loss. -/
theorem two_term (e t r f : ℕ) (ht : e ≤ t) (ht' : 2 ≤ t)
    (hf : f ≤ r) : e*r + 2*f ≤ 2*t*r := by
  nlinarith only [Nat.mul_le_mul_right r ht,Nat.mul_le_mul_right r ht',hf]

theorem determinant_comparison (P m k J : ℝ) (hp : 0 < P) (hm : 16 ≤ m)
    (hJ : 1024*k*J ≤ m*P)
    (hpf : m*P ≤ m*P/4 + 512*k*J) : False := by
  nlinarith only [hJ,hpf,mul_pos (show 0 < m by linarith) hp]

end GraphOrderProduct

#print axioms GraphOrderProduct.one_linear_rank
#print axioms GraphOrderProduct.good_mass
#print axioms GraphOrderProduct.deep
#print axioms GraphOrderProduct.deep_term
#print axioms GraphOrderProduct.two_term
#print axioms GraphOrderProduct.rank_limit
#print axioms GraphOrderProduct.determinant_comparison
