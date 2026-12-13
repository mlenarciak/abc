module

/- Transfer from a single block of the normal-form transport discrepancy
   to a lower bound for the cost. The block matrices need only satisfy
   the two absolute row bounds and the stated rank inequality. -/

public import RankCost
public import OAI.NumberTheory.ABC.Transport.Core
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace ABCHeight.Displacement

open Matrix Real Finset OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport
open scoped Kronecker

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {R : Matrix I I ℤ} {h u v ε d : ℝ} {M L W : I → Matrix B B ℝ}

omit [DecidableEq B] in
private theorem diagonal_bound (b : ∀ i, Bounded (M i) u) :
    Bounded (blockDiagonal M) u := by
  rintro ⟨k,i⟩
  rw [Fintype.sum_prod_type]
  simp only [blockDiagonal_apply,apply_ite abs,abs_zero,Fintype.sum_ite_eq]
  exact b i k

@[expose] public def lift (B : Type) [DecidableEq B] (R : Matrix I I ℤ) :
    Matrix (B × I) (B × I) ℝ :=
  (1 : Matrix B B ℝ) ⊗ₖ (R.map (Int.castRingHom ℝ))

omit [DecidableEq I] in
private theorem lift_bound (B : Type) [Fintype B] [DecidableEq B] (b : RowCost R h) :
    Bounded (lift B R) h := by
  rintro ⟨k,i⟩
  rw [Fintype.sum_prod_type]
  simp only [lift,kronecker_apply,one_apply,map_apply,Int.coe_castRingHom,ite_mul,one_mul,
    zero_mul,apply_ite abs,abs_zero,← ite_sum_zero,Fintype.sum_ite_eq]
  exact b i

private theorem lift_det (B : Type) [Fintype B] [DecidableEq B] (hne : R.det ≠ 0) :
    1 ≤ |(lift B R).det| := by
  have ha : 1 ≤ |(R.map (Int.castRingHom ℝ)).det| := by
    change 1 ≤ |((Int.castRingHom ℝ).mapMatrix R).det|
    rw [← RingHom.map_det,Int.coe_castRingHom]
    change (1:ℝ) ≤ |(R.det:ℝ)|
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  unfold lift
  rw [det_kronecker,det_one,one_pow,one_mul,abs_pow]
  exact one_le_pow₀ ha

/-- A row cost obstruction for an integral transport with a normalized
invertible block. The input bound and the inverse output bound are
measured in a common basis. -/
public theorem block_displacement [Nonempty I] [Nonempty B]
    (hne : R.det ≠ 0) (hR : RowCost R h)
    (inv : ∀ i, W i * L i = 1) (hu : ∀ i, Bounded (W i) u)
    (hv : ∀ i, Bounded (M i) v) (gap : u+v ≤ -d)
    (low : LowRank (ε * Fintype.card I * Fintype.card B)
      (lift B R * blockDiagonal M - blockDiagonal L * lift B R))
    (hd : 0 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/4) :
    d ≤ 8*ε*(h+2) := by
  have h := low.neg.mul_left (blockDiagonal W)
  have hi : blockDiagonal W * blockDiagonal L = 1 := by
    rw [← blockDiagonal_mul,show (fun i => W i * L i) = 1 by funext i; exact inv i,
      blockDiagonal_one]
  rw [neg_sub, Matrix.mul_sub, ← Matrix.mul_assoc,hi,Matrix.one_mul,← Matrix.mul_assoc] at h
  refine rank_displacement (lift_det B hne) (lift_bound B hR)
    (diagonal_bound hu) (diagonal_bound hv) gap ?_ hd he he'
  rw [Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card B : ℝ), ← mul_assoc]
  exact h

/-- Tail estimate in a single nonempty Taylor block. Here z is the
logarithm of the ratio of output and input coordinate scales. -/
public theorem taylor_bound [Nonempty I] [Nonempty B]
    (hne : R.det ≠ 0) (hR : RowCost R h)
    (inv : ∀ i, W i * L i = 1) (hu : ∀ i, Bounded (W i) u)
    (hv : ∀ i, Bounded (M i) v)
    (low : LowRank (ε * Fintype.card I * Fintype.card B)
      (lift B R * blockDiagonal M - blockDiagonal L * lift B R))
    {m z : ℝ} (hm : 0 < m) (gap : u+v ≤ m*(3-3*z/4))
    (hh : 0 ≤ h) (he : 0 < ε) (he' : ε ≤ 1/4) :
    z ≤ 4 + 32*ε*(h+2)/(3*m) := by
  rcases le_total z 4 with h₀ | h₀
  · exact h₀.trans (le_add_of_nonneg_right (by positivity))
  have hd : 0 ≤ m*(3*z/4-3) :=
    mul_nonneg hm.le (by linarith only [h₀])
  have hs := block_displacement hne hR inv hu hv (by linarith only [gap]) low hd he he'
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 3*m)]
  linarith only [hs]

#print axioms taylor_bound
end ABCHeight.Displacement
