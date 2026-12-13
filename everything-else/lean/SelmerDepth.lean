import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-! Bounded-depth torsion, bordered symmetric matrices and alternating pairings. -/

namespace SelmerDepth

variable (A : Type*) [AddCommGroup A]

/-- The subgroup of elements annihilated by multiplication by `n`. -/
def killed (n : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α := A) n).ker

/-- Multiplication by m takes A[nm] into A[n]. -/
private def step (n m : ℕ) : killed A (n * m) →+ killed A n where
  toFun x := ⟨m • (x : A), by
    change n • (m • (x : A)) = 0
    rw [← mul_nsmul']
    exact x.property⟩
  map_zero' := Subtype.ext (nsmul_zero m)
  map_add' x y := Subtype.ext (nsmul_add (x : A) (y : A) m)

variable [Finite A]

/-- The kernel of the step embeds in A[m] and its image embeds in A[n]. -/
theorem card_killed_mul_le (n m : ℕ) :
    Nat.card (killed A (n*m)) ≤ Nat.card (killed A n) * Nat.card (killed A m) := by
  let f := step A n m
  let includeKer : f.ker → killed A m := fun x =>
    ⟨x.val.val, congrArg Subtype.val (show f x.val = 0 from x.property)⟩
  have inj : Function.Injective includeKer := by
    intro x y h
    have same : x.val.val = y.val.val := congrArg (fun z : killed A m => (z : A)) h
    exact Subtype.ext (Subtype.ext same)
  calc
    Nat.card (killed A (n*m)) = Nat.card ((killed A (n*m)) ⧸ f.ker) * Nat.card f.ker :=
      f.ker.card_eq_card_quotient_mul_card_addSubgroup
    _ = Nat.card f.range * Nat.card f.ker := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    _ ≤ _ := Nat.mul_le_mul (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
      (Nat.card_le_card_of_injective includeKer inj)

/-- Applies to every natural base and depth, including p=2 and k=0. -/
theorem card_killed_pow_le (p k : ℕ) :
    Nat.card (killed A (p^k)) ≤ Nat.card (killed A p)^k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have hz (x : killed A 1) : (x : A) = 0 := by
      simpa only [one_nsmul] using (show (1 : ℕ) • (x : A) = 0 from x.property)
    letI : Subsingleton (killed A 1) := ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
    exact Nat.card_unique.le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (card_killed_mul_le A (p^k) p).trans (Nat.mul_le_mul_right _ ih)

open Matrix

section Bordered

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
variable {R : Matrix I I K} {C : Matrix I J K} {x x' : I → K} {y y' : J → K}

/-- The top row determines the border coordinates if the column evaluations
map the kernel of the symmetric leading block onto the border space. -/
theorem bordered_top_determines_y (hR : Rᵀ = R)
    (onto : Function.Surjective (fun u : {u : I → K // R *ᵥ u = 0} => Cᵀ *ᵥ u.val))
    (top : R *ᵥ x + C *ᵥ y = R *ᵥ x' + C *ᵥ y') : y = y' := by
  classical
  funext j
  obtain ⟨u, hu⟩ := onto (Pi.single j 1)
  change Cᵀ *ᵥ u.val = Pi.single j 1 at hu
  have uR : u.val ᵥ* R = 0 := by
    rw [← mulVec_transpose, hR]
    exact u.property
  have eval (a : I → K) (b : J → K) : dotProduct u.val (R *ᵥ a + C *ᵥ b) = b j := by
    rw [dotProduct_add, dotProduct_mulVec, uR, zero_dotProduct, zero_add,
      ← dotProduct_transpose_mulVec, hu, dotProduct_single_one]
  simpa only [eval] using congrArg (dotProduct u.val) top

/-- Two bordered systems with the same targets have the same solution if
their lower-right blocks agree on the border coordinates of the first solution. -/
theorem bordered_affine_solutions_eq (hR : Rᵀ = R)
    (hC : Function.Bijective (fun u : {u : I → K // R *ᵥ u = 0} => Cᵀ *ᵥ u.val))
    (D D' : Matrix J J K) (top : R *ᵥ x + C *ᵥ y = R *ᵥ x' + C *ᵥ y')
    (bottom : Cᵀ *ᵥ x + D *ᵥ y = Cᵀ *ᵥ x' + D' *ᵥ y')
    (agree : D *ᵥ y = D' *ᵥ y) : x = x' ∧ y = y' := by
  obtain rfl := bordered_top_determines_y hR hC.surjective top
  rw [agree] at bottom
  have hxR : R *ᵥ (x - x') = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    exact add_right_cancel top
  have hxC : Cᵀ *ᵥ (x - x') = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    exact add_right_cancel bottom
  have h := hC.injective (a₁ := ⟨x - x', hxR⟩) (a₂ := ⟨0, by simp⟩) (by simpa using hxC)
  exact ⟨sub_eq_zero.mp (congrArg Subtype.val h), rfl⟩

end Bordered

/-- Adding one row and column to an invertible matrix gives an invertible
matrix precisely when the new diagonal differs from the Schur correction. -/
theorem one_column_schur_criterion {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) [Invertible A] (c : Matrix I (Fin 1) K) (r : Matrix (Fin 1) I K)
    (δ : K) :
    IsUnit (fromBlocks A c r (fun _ _ : Fin 1 => δ)) ↔ δ ≠ (r * ⅟A * c) 0 0 := by
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_fin_one, isUnit_iff_ne_zero, Matrix.sub_apply, sub_ne_zero]

/-- In the two-prime Schur complement over F₂ the mutual Legendre bit `e`
cancels from the determinant. -/
theorem two_prime_schur_det (e b : ZMod 2) :
    (!![1 + e, e + b; e + b, 1 + e]).det = 1 + b := by
  rw [Matrix.det_fin_two]
  fin_cases e <;> fin_cases b <;> decide

/-- If the evaluations given by the columns of `C` identify the kernel of a
symmetric matrix `R` with the full coordinate space of the border, then the
bordered matrix has trivial kernel for every lower-right block `D`. -/
theorem bordered_mulVec_eq_zero {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (R : Matrix I I K) (C : Matrix I J K) (hR : Rᵀ = R)
    (hC : Function.Bijective (fun u : {u : I → K // R *ᵥ u = 0} => Cᵀ *ᵥ u.val))
    (D : Matrix J J K) (v : I ⊕ J → K) (hv : (fromBlocks R C Cᵀ D) *ᵥ v = 0) :
    v = 0 := by
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  rw [fromBlocks_mulVec] at hv
  have top : R *ᵥ x + C *ᵥ y = 0 := funext fun i => congrFun hv (.inl i)
  have bottom : Cᵀ *ᵥ x + D *ᵥ y = 0 := funext fun j => congrFun hv (.inr j)
  obtain ⟨hx, hy⟩ := bordered_affine_solutions_eq (x' := 0) (y' := 0) hR hC D D
    (by simpa using top) (by simpa using bottom) rfl
  exact funext fun i => Sum.casesOn i (congrFun hx) (congrFun hy)

/-- On a space with two basis vectors the radical of an alternating bilinear
form is determined by the single pairing between them. -/
theorem alternating_ker_fin_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 2) K V) (B : LinearMap.BilinForm K V) (hB : B.IsAlt)
    [Decidable (B (b 0) (b 1) = 0)] :
    LinearMap.ker B = if B (b 0) (b 1) = 0 then ⊤ else ⊥ := by
  have swap := (hB.neg_eq (b 0) (b 1)).symm
  split_ifs with h
  · have hzero : B = 0 := by
      apply LinearMap.BilinForm.ext_basis b
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hB.self_eq_zero, swap, h]
    simp [hzero]
  · apply eq_bot_iff.mpr
    intro x hx
    have decomp : b.repr x 0 • b 0 + b.repr x 1 • b 1 = x := by
      simpa only [Fin.sum_univ_two] using b.sum_repr x
    have eval (i : Fin 2) : b.repr x 0 * B (b 0) (b i) + b.repr x 1 * B (b 1) (b i) = 0 := by
      have hx' := congrArg (fun f : V →ₗ[K] K => f (b i)) (LinearMap.mem_ker.mp hx)
      rw [← decomp] at hx'
      simpa using hx'
    have h₀ : b.repr x 0 = 0 := by simpa [hB.self_eq_zero, h] using eval 1
    have h₁ : b.repr x 1 = 0 := by simpa [hB.self_eq_zero, swap, h] using eval 0
    simpa [h₀, h₁] using decomp.symm

/-- On the quartic covering for the class of `-1`, the product of the two
conjugate tangent forms is `2 * d` times a square. -/
theorem tangent_norm_identity {R : Type*} [CommRing R] (z d Y m A B u v t : R)
    (hz : 1 + z ^ 2 = 2 * d * Y ^ 2)
    (hA : A = 4 * Y * d ^ 2 * m) (hB : B = 2 * d ^ 3 * z ^ 2 * m ^ 2)
    (ht : t ^ 2 = -u ^ 4 + A * u ^ 2 * v ^ 2 - B * v ^ 4) :
    (u ^ 2 + z * t - A * v ^ 2) * (u ^ 2 - z * t - A * v ^ 2) =
      2 * d * (Y * u ^ 2 - d * m * (2 + z ^ 2) * v ^ 2) ^ 2 := by
  subst A B
  linear_combination (u ^ 4 - 8 * d ^ 3 * m ^ 2 * v ^ 4) * hz - z ^ 2 * ht

/-- Multiplication by 1 + i on the Gaussian basis over the field of three elements. -/
def gaussianRotation : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, -1; 1, 1]

/-- Complex conjugation on the same basis. -/
def gaussianConjugation : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 0, -1]

/-- The order-eight rotation and the reflection satisfy the semidihedral relations.
Both generators have determinant minus one, so the determinant twist negates each. -/
theorem gaussian_generator_relations :
    gaussianRotation ^ 4 = -1 ∧ gaussianConjugation ^ 2 = 1 ∧
    gaussianConjugation * gaussianRotation * gaussianConjugation = gaussianRotation ^ 3 ∧
    gaussianRotation.det = -1 ∧ gaussianConjugation.det = -1 := by
  decide

/-- Each reflection fixes exactly three vectors, including zero, in both representations. -/
theorem gaussian_reflection_fixed_counts :
    (Finset.univ.filter (fun v : Fin 2 → ZMod 3 => gaussianConjugation *ᵥ v = v)).card = 3 ∧
    (Finset.univ.filter (fun v : Fin 2 → ZMod 3 => (-gaussianConjugation) *ᵥ v = v)).card = 3 := by
  decide

/-- The rotation distinguishes the natural representation from its determinant twist by trace. -/
theorem gaussian_rotation_traces :
    gaussianRotation.trace = 2 ∧ (-gaussianRotation).trace = 1 ∧
    gaussianRotation.trace ≠ (-gaussianRotation).trace := by
  decide

end SelmerDepth

#print axioms SelmerDepth.card_killed_mul_le
#print axioms SelmerDepth.card_killed_pow_le
#print axioms SelmerDepth.bordered_top_determines_y
#print axioms SelmerDepth.bordered_affine_solutions_eq
#print axioms SelmerDepth.one_column_schur_criterion
#print axioms SelmerDepth.two_prime_schur_det
#print axioms SelmerDepth.bordered_mulVec_eq_zero
#print axioms SelmerDepth.alternating_ker_fin_two
#print axioms SelmerDepth.tangent_norm_identity
#print axioms SelmerDepth.gaussian_generator_relations
#print axioms SelmerDepth.gaussian_reflection_fixed_counts
#print axioms SelmerDepth.gaussian_rotation_traces
