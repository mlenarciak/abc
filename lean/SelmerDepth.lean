import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Bounded-depth torsion and the kernel of a bordered symmetric matrix. -/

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

/-- If the evaluations given by the columns of `C` identify the kernel of a
symmetric matrix `R` with the full coordinate space of the border, then the
bordered matrix has trivial kernel for every lower-right block `D`. -/
theorem bordered_mulVec_eq_zero {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (R : Matrix I I K) (C : Matrix I J K) (hR : Rᵀ = R)
    (hC : Function.Bijective (fun u : {u : I → K // R *ᵥ u = 0} => Cᵀ *ᵥ u.val))
    (D : Matrix J J K) (v : I ⊕ J → K) (hv : (fromBlocks R C Cᵀ D) *ᵥ v = 0) :
    v = 0 := by
  classical
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  rw [fromBlocks_mulVec] at hv
  have top : R *ᵥ x + C *ᵥ y = 0 := funext fun i => congrFun hv (.inl i)
  have bottom : Cᵀ *ᵥ x + D *ᵥ y = 0 := funext fun j => congrFun hv (.inr j)
  have hy : y = 0 := by
    funext j
    obtain ⟨u, hu⟩ := hC.surjective (Pi.single j 1)
    change Cᵀ *ᵥ u.val = Pi.single j 1 at hu
    have uR : u.val ᵥ* R = 0 := by
      rw [← mulVec_transpose, hR]
      exact u.property
    have h := congrArg (dotProduct u.val) top
    rw [dotProduct_add, dotProduct_mulVec, uR, zero_dotProduct, zero_add,
      ← dotProduct_transpose_mulVec, hu, dotProduct_single_one, dotProduct_zero] at h
    exact h
  have hxR : R *ᵥ x = 0 := by simpa [hy] using top
  have hxC : Cᵀ *ᵥ x = 0 := by simpa [hy] using bottom
  have hx := hC.injective (a₁ := ⟨x, hxR⟩) (a₂ := ⟨0, by simp⟩) (by simpa using hxC)
  exact funext fun i => Sum.casesOn i (congrFun (congrArg Subtype.val hx)) (congrFun hy)

end SelmerDepth

#print axioms SelmerDepth.card_killed_mul_le
#print axioms SelmerDepth.card_killed_pow_le
#print axioms SelmerDepth.bordered_mulVec_eq_zero
