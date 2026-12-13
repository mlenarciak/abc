import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
Selected finite steps of the bounded-height curve count and order mass
argument. For complementary minors the rows are ordered as evaluation
rows followed by kernel rows. The Gram determinants remove the signs
from the chosen column partition.
-/
namespace ClusterOrderMass
open Matrix
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]

/-- At a vertex the minor on translated monomials is triangular. -/
theorem vertex_minor {V : Type*} [AddCommGroup V] {m : ℕ}
    (c : V → R) (a : V) (w : V →+ ℝ) (row : Fin m → V)
    (hmax : ∀ b, c b ≠ 0 → w b ≤ w a)
    (hs : StrictMono (fun i => w (row i))) :
    (Matrix.of fun i j => c (a + row j - row i)).det = (c a)^m := by
  let T := Matrix.of (fun i j => c (a + row j - row i))
  have hl : T.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    dsimp [T]
    by_contra hn
    have hh := hmax _ hn
    rw [map_sub,map_add] at hh
    have ht : w (row i) < w (row j) := hs hij
    linarith
  rw [Matrix.det_of_lowerTriangular T hl]
  simp [T]

/-- Complementary evaluation and relation minors after a common column split. -/
theorem complementary_blocks (A : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (D : Matrix κ κ R)
    (h : A*Cᵀ + B*Dᵀ = 0) :
    (fromBlocks A B C D).det * D.det = A.det * (C*Cᵀ+D*Dᵀ).det := by
  have hh := Matrix.det_mul (fromBlocks A B C D) (fromBlocks 1 Cᵀ 0 Dᵀ)
  rw [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,add_zero,h,Matrix.mul_one,Matrix.mul_zero,add_zero,
      det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,one_mul,det_transpose] at hh
  exact hh.symm

theorem squared_complementary [IsDomain R]
    (A : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (D : Matrix κ κ R)
    (h : A*Cᵀ + B*Dᵀ = 0)
    (hg : (C*Cᵀ+D*Dᵀ).det ≠ 0) :
    A.det^2 * (C*Cᵀ+D*Dᵀ).det = (A*Aᵀ+B*Bᵀ).det * D.det^2 := by
  let T := fromBlocks A B C D
  have hh : T.det^2 = (A*Aᵀ+B*Bᵀ).det * (C*Cᵀ+D*Dᵀ).det := by
    rw [sq]
    calc
      _ = T.det * Tᵀ.det := by rw [Matrix.det_transpose]
      _ = _ := by
        rw [← Matrix.det_mul]
        unfold T
        rw [fromBlocks_transpose,fromBlocks_multiply,h,det_fromBlocks_zero₁₂]
  have hc : T.det * D.det = A.det * (C*Cᵀ+D*Dᵀ).det :=
    complementary_blocks A B C D h
  apply mul_right_cancel₀ hg
  rw [mul_assoc, ← sq, ← mul_pow, ← hc, mul_pow, hh]
  ring

end ClusterOrderMass

#print axioms ClusterOrderMass.vertex_minor
#print axioms ClusterOrderMass.complementary_blocks
#print axioms ClusterOrderMass.squared_complementary
namespace ClusterOrderMass
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- Transpose of the move from one reference monomial to another. -/
theorem pivot (P : Matrix ι ι R) (k : ι) :
    (Matrix.of fun i j => if i = k then -P k j else P i j - P k j).det =
      -P.det := by
  let Q : Matrix ι ι R := P.updateRow k ((-1:R) • P k)
  have hq : Q.det = -P.det := by
    unfold Q
    rw [det_updateRow_smul,updateRow_eq_self,neg_one_mul]
  rw [← hq]
  apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = k then 0 else 1) k (by simp)
  intro i j
  by_cases h : i = k
  · subst i
    simp [Q]
  · simp [Q,h,updateRow_ne,sub_eq_add_neg]

/-- Clearance of one common divisor per row. -/
theorem row_divisors (P : Matrix ι ι R) (d : ι → R)
    (hd : ∀ i j, d i ∣ P i j) :
    (∏ i, d i) ∣ P.det := by
  choose q hq using hd
  let Q := Matrix.of q
  have he : P = Matrix.of (fun i j => d i * Q i j) := by
    ext i j
    exact hq i j
  rw [he,det_mul_column]
  exact dvd_mul_right _ _

end ClusterOrderMass
#print axioms ClusterOrderMass.pivot
#print axioms ClusterOrderMass.row_divisors
namespace ClusterOrderMass
open Finset

/-- Only one weight at each place is lost in the product formula. -/
theorem omitted_minima {V U : Type*} [Fintype V] [Fintype U] [DecidableEq U]
    (w : V → U → ℝ) (k : V → U) (hw : ∀ i, ∑ v, w v i = 0) :
    (∑ v, ∑ i ∈ univ.erase (k v), w v i) = -(∑ v, w v (k v)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← sum_add_distrib]
  calc
    _ = ∑ v, ∑ i, w v i := by
      apply sum_congr rfl
      intro v _
      exact sum_erase_add _ _ (mem_univ (k v))
    _ = 0 := by rw [sum_comm];simp [hw]

/-- Comparison of the omitted reference cost to the determinant size. -/
theorem box_budget {x y T C A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < T) (ha : C*A ≤ y*T) (hb : C*B ≤ x*T) :
    C*(x*A+y*B) ≤ 2*((x+1)*(y+1)-1)*T := by
  calc
    _ = x*(C*A) + y*(C*B) := by ring
    _ ≤ x*(y*T) + y*(x*T) := add_le_add
      (mul_le_mul_of_nonneg_left ha hx.le) (mul_le_mul_of_nonneg_left hb hy.le)
    _ ≤ _ := by nlinarith [mul_pos hx ht, mul_pos hy ht]

/-- Consequence of shrinking a ball, with the packing constants in the proof. -/
theorem packing {R C m : ℝ} (hc : 1 ≤ C) (hr : 0 ≤ R) (hm : m ≤ R) :
    2*C*(R+m) + R ≤ (16*C*R)/2 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ C) (sub_nonneg.mpr hm),
    mul_nonneg (sub_nonneg.mpr hc) hr]

/-- Comparison of the small and large contributions for K relation lattices. -/
theorem exponents {G K T L : ℝ} (ht : 0 < T) (h : K*T^10 = G^5*L^2) :
    (G/T^2)^5*T*L^2 = K*T ∧ (K*T)^10 = K^9*G^5*L^2 := by
  constructor
  · field_simp
    linear_combination -h
  · rw [mul_pow, pow_succ K 9, mul_assoc,h]
    ring

end ClusterOrderMass
#print axioms ClusterOrderMass.omitted_minima
#print axioms ClusterOrderMass.box_budget
#print axioms ClusterOrderMass.packing
#print axioms ClusterOrderMass.exponents


namespace ClusterOrderMass

section SubsetSums
variable {V : Type*} [AddCommGroup V]

private def bits {k : ℕ} (v : Fin k → V) (b : Fin k → Bool) : V :=
  ∑ i, if b i then v i else 0

private theorem bits_cons {k : ℕ} (v : Fin (k+1) → V) (b : Fin (k+1) → Bool) :
    bits v b = (if b 0 then v 0 else 0) +
      bits (fun i : Fin k => v i.succ) (fun i => b i.succ) := by
  unfold bits
  rw [Fin.sum_univ_succ]

variable (ρ : V → ℝ) (hz : ρ 0 = 0)
    (hneg : ∀ a, ρ (-a) = ρ a) (hadd : ∀ a b, ρ (a+b) ≤ ρ a + ρ b)

include hz hneg hadd in
private theorem small_tail {k : ℕ} (v : Fin k → V)
    (a b : Fin k → Bool) {C : ℝ} (hc : 0 < C)
    (hmax : ∀ i, ρ (v i) ≤ C)
    (hdrop : ∀ i j, i < j → 2 * ρ (v j) ≤ ρ (v i)) :
    ρ (bits v a - bits v b) < 2*C := by
  induction k generalizing C with
  | zero => simp [bits,hz,hc]
  | succ k ih =>
    rw [bits_cons,bits_cons v b,add_sub_add_comm]
    apply lt_of_le_of_lt (hadd _ _)
    have h : ρ ((if a 0 then v 0 else 0) - (if b 0 then v 0 else 0)) ≤ C := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp [hz,hneg,hc.le,hmax]
    have ht := ih (fun i : Fin k => v i.succ) (fun i => a i.succ)
      (fun i => b i.succ) (half_pos hc)
      (fun i => by
        linarith only [hdrop 0 i.succ (Fin.succ_pos i),hmax 0])
      (fun i j e => hdrop _ _ (Fin.succ_lt_succ_iff.mpr e))
    exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt h ht) (by ring)


include hz hneg hadd in
/-- Every distinct binary choice gives a different sum, independently
of how distorted the norm is in the ambient exponent coordinates. -/
theorem diameter_sums {k : ℕ} (v : Fin k → V)
    (hp : ∀ i, 0 < ρ (v i))
    (hdrop : ∀ i j, i < j → 2 * ρ (v j) ≤ ρ (v i)) :
    Function.Injective (fun b : Fin k → Bool =>
      ∑ i, if b i then v i else 0) := by
  change Function.Injective (bits v)
  induction k with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro a b eq
    rw [bits_cons,bits_cons v b] at eq
    let u : Fin k → V := fun i => v i.succ
    have hu : ∀ i j, i < j → 2 * ρ (u j) ≤ ρ (u i) :=
      fun i j h => hdrop _ _ (Fin.succ_lt_succ_iff.mpr h)
    have ht := small_tail ρ hz hneg hadd u (fun i => a i.succ)
      (fun i => b i.succ) (half_pos (hp 0))
      (fun i => by unfold u; linarith only [hdrop 0 i.succ (Fin.succ_pos i)]) hu
    have he : bits u (fun i => a i.succ) - bits u (fun i => b i.succ) =
        (if b 0 then v 0 else 0) - (if a 0 then v 0 else 0) := by
      unfold u
      rw [sub_eq_sub_iff_add_eq_add]
      exact (add_comm _ _).trans eq
    rw [he, mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at ht
    have h0 : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp_all only [Bool.false_eq_true,
        ↓reduceIte, zero_sub, sub_zero, lt_self_iff_false]
    rw [h0] at eq
    have hj := ih u (fun i => hp i.succ) hu (add_left_cancel eq)
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun hj i

end SubsetSums

end ClusterOrderMass
#print axioms ClusterOrderMass.diameter_sums
