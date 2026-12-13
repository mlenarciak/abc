module

public import Axis
import OAI.NumberTheory.ABC.Decoder.Group

/-!
The Pascal subgroup acts on the first s coordinates, with the last column
reserved for the abelian normal subgroup. The direction is integral, and
its additive law holds over arbitrary commutative rings.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra

variable {s : ℕ} {R : Type} [CommRing R]

/-- Pascal generator on the first block. The entries in column s vanish. -/
@[expose] public def pascal (s : ℕ) : G s ℤ :=
  G.ofEntry fun r => ((s - 1 - r.i.val).choose (r.j.val - r.i.val) : ℤ)

public lemma pascal_apply (x : R) {i j : Fin (s+1)} (h : i ≤ j) :
    (axis (pascal s) x) i j =
      x ^ (j.val-i.val) * ((s-1-i.val).choose (j.val-i.val) : R) := by
  rcases h.eq_or_lt with rfl | lt
  · simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact Unitriangular.diag_one _ _
  · change entry (axis (pascal s) x) ⟨i,j,lt⟩ = _
    change x ^ (j.val-i.val) * entry (Unitriangular.map (Int.castRingHom R) (pascal s)) ⟨i,j,lt⟩ = _
    simp only [entry_map, pascal, entry_ofEntry, Int.coe_castRingHom, Int.cast_natCast]

/-- Dilation of the Pascal generator is a one-parameter subgroup. -/
public theorem horizontal_pascal (s : ℕ) : Horizontal (pascal s) := by
  intro R _ x y
  apply entry_ext
  rintro ⟨i,j,hij⟩
  unfold entry
  rw [pascal_apply _ hij.le, add_pow, Finset.sum_mul, Unitriangular.mul_apply]
  let I := Finset.univ.filter (fun k : Fin (s+1) => i ≤ k ∧ k ≤ j)
  have he : ∑ k ∈ I, (axis (pascal s) x) i k * (axis (pascal s) y) k j =
      ∑ k, (axis (pascal s) x) i k * (axis (pascal s) y) k j := by
    refine Finset.sum_filter_of_ne ?_
    intro k _ h
    have hx := left_ne_zero_of_mul h
    have hy := right_ne_zero_of_mul h
    exact ⟨le_of_not_gt fun h' => hx (Unitriangular.below_diag_zero _ h'),
      le_of_not_gt fun h' => hy (Unitriangular.below_diag_zero _ h')⟩
  rw [← he]
  refine Finset.sum_bij (fun n hn => (⟨i.val+n, by
    have := Finset.mem_range.mp hn
    omega⟩ : Fin (s+1))) ?_ ?_ ?_ ?_
  · intro n hn
    have := Finset.mem_range.mp hn
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · intro a _ b _ hab
    exact Nat.add_left_cancel (congrArg Fin.val hab)
  · intro k hk
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
    exact ⟨k.val-i.val, Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩
  · intro n hn
    have hn' := Finset.mem_range.mp hn
    let k : Fin (s+1) := ⟨i.val+n, by omega⟩
    have hk : k.val = i.val+n := rfl
    have hik : i ≤ k := Fin.le_def.mpr (by omega)
    have hkj : k ≤ j := Fin.le_def.mpr (by omega)
    rw [pascal_apply _ hik, pascal_apply _ hkj, hk,
      Nat.add_sub_cancel_left, show j.val - (i.val+n) = j.val-i.val-n by omega,
      show s-1-(i.val+n) = s-1-i.val-n by omega]
    have hc : ((s-1-i.val).choose (j.val-i.val) : R) * ((j.val-i.val).choose n : R) =
        ((s-1-i.val).choose n : R) * ((s-1-i.val-n).choose (j.val-i.val-n) : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      exact congrArg (Nat.cast (R := R)) (Nat.choose_mul (n := s-1-i.val) (k := j.val-i.val) (s := n) (by omega))
    rw [← mul_assoc, mul_assoc (x ^ n * _), mul_comm (((j.val-i.val).choose n : R)), hc]
    ring

end OAI.NumberTheory.ABC.Decoder
