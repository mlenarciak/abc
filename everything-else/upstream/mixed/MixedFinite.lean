module
public import MixedHarmonic

/-! Reduction of the square Laplacian test modulo all sufficiently large primes. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed.Row
open Finset Filter OAI.NumberTheory.ABC.Polar
open scoped Classical
variable {I J C R : Type} [Fintype I] [Fintype C] [CommRing R]

def slice (I C : Type) [Fintype I] [Fintype C] (r d : ℕ) :=
  (box I C r).filter (fun m => wt (fun _ => 1) m + 1 = d)

@[simp] theorem mem_slice {m : Mon (I × C)} {r d : ℕ} :
    m ∈ slice I C r d ↔ safe r m ∧ wt (fun _ => 1) m + 1 = d := by
  simp [slice]

abbrev Index (I J C : Type) [Fintype I] [Fintype C] (r d : ℕ) :=
  (J × C) × ↥(slice I C r d)

def ins (r d : ℕ) :
    (Index I J C r d → R) →ₗ[R] (J × C → Vec (I × C) R) where
  toFun x a m := if hm : m ∈ slice I C r d then x (a,⟨m,hm⟩) else 0
  map_add' u v := by
    funext a m
    by_cases h : m ∈ slice I C r d <;> simp [h, -mem_slice]
  map_smul' t v := by
    funext a m
    by_cases h : m ∈ slice I C r d <;> simp [h, -mem_slice]

def cut (r d : ℕ) :
    (J × C → Vec (I × C) R) →ₗ[R] (Index I J C r d → R) where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ins_apply {r d : ℕ} (x : Index I J C r d → R) (a : J × C) (m : Mon (I × C)) :
    ins r d x a m = if hm : m ∈ slice I C r d then x (a,⟨m,hm⟩) else 0 := rfl

theorem cut_ins {r d : ℕ} (x : Index I J C r d → R) : cut r d (ins r d x) = x := by
  funext a
  exact dite_eq_left a.2.property

theorem ins_mem {r d : ℕ} (x : Index I J C r d → R) (a : J × C)
    (m : Mon (I × C)) (h : ins r d x a m ≠ 0) : m ∈ slice I C r d := by
  by_contra hn
  exact h (dite_eq_right hn)

theorem ins_cut (r d : ℕ) (y : J × C → Vec (I × C) R)
    (hy : ∀ a m, y a m ≠ 0 → m ∈ slice I C r d) : ins r d (cut r d y) = y := by
  funext a m
  rw [ins_apply]
  split
  · rfl
  · rename_i hn
    exact (not_ne_iff.mp (mt (hy a m) hn)).symm

variable [Fintype J]

def square (A : I → J → ℤ) (C : Type) [Fintype C] (r d : ℕ) (R : Type) [CommRing R] :
    (Index I J C r d → R) →ₗ[R] (Index I J C r d → R) :=
  (cut r d).comp ((lap A r).comp (ins r d))

theorem square_nat (A : I → J → ℤ) (r d : ℕ) (x : Index I J C r d → ℤ)
    (i : Index I J C r d) :
    square A C r d R (fun j => (x j : R)) i = (square A C r d ℤ x i : R) := by
  let f := Int.castRingHom R
  have hh : ins r d (fun j => (x j : R)) =
       (fun a m => f (ins r d x a m)) := by
    funext a m
    rw [ins_apply, ins_apply]
    split <;> simp [f]
  change lap A r (ins r d (fun j => (x j : R))) i.1 i.2 = f (lap A r (ins r d x) i.1 i.2)
  rw [hh, lap_map]

theorem square_inj [Nonempty I] {A : I → J → ℤ} {r d : ℕ}
    (hA : Moments A) (hr : 0 < r) (hd : 100 * d ≤ Fintype.card I * r) :
    Function.Injective (square A C r d ℝ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hv : ins r d x = 0 := by
    apply real_harmonic hA hr hd
    · exact fun a m hn => mem_slice.mp (ins_mem x a m hn)
    · intro a m hn
      exact congrFun hx (a,⟨m, ins_mem x a m hn⟩)
  rw [← cut_ins x, hv, map_zero]

theorem square_large [Nonempty I] {A : I → J → ℤ} {r d : ℕ}
    (hA : Moments A) (hr : 0 < r) (hd : 100 * d ≤ Fintype.card I * r) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Function.Injective (square A C r d (ZMod p)) := by
  classical
  exact finite_test (square A C r d) (fun _ _ => square_nat A r d) (square_inj hA hr hd)

end ABCHeight.Mixed.Row
