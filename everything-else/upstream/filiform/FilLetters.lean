module

public import FilEmbedding
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.Coprime.Lemmas
public import OAI.NumberTheory.ABC.Witt.Basic

/-!
The integral shift and the two polynomial directions. For p > s the
scalar multiplying the central entry can be chosen to be 1 in W_s(F_p).
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra

variable {s : ℕ} [NeZero s]

theorem column_first (x : ℤ) :
    column (spike (0 : Fin s) x) = Decoder.simple (top s) x := by
  apply entry_ext
  intro r
  rw [entry_column, entry_simple, spike]
  have h : (Root.simple (top s)).j.val = s := by
    change s-1+1=s
    have := NeZero.pos s
    omega
  by_cases hr : r.j.val = s
  · rw [ite_eq_left hr]
    have he : 0 = rowOf r ↔ Root.simple (top s) = r := by
      constructor
      · intro e
        have hi : 0 = s-1-r.i.val := congrArg Fin.val e
        apply Root.ext <;> apply Fin.ext
        · change s-1 = r.i.val
          have := r.lt
          omega
        · exact h.trans hr.symm
      · rintro rfl
        apply Fin.ext
        change 0 = s-1-(s-1)
        omega
    exact if_congr he rfl rfl
  · have hh : Root.simple (top s) ≠ r := by rintro rfl; exact hr h
    rw [ite_eq_right hr, ite_eq_right hh]

theorem lift_A (d y : ℤ) :
    lift s d (A s y) = Decoder.simple (top s) (d*y) := by
  rw [lift_apply]
  change column (d • moment s (spike 0 y)) * D s 0 = _
  rw [moment_spike, Fin.val_zero, basis_zero, spike_smul, spike_smul,
    column_first, D_zero, mul_one, mul_one]

theorem lift_B (d y : ℤ) : lift s d (B s y) = D s y := by
  rw [lift_apply]
  change column (d • moment s 0) * D s y = _
  rw [map_zero, smul_zero, column_zero, one_mul]

omit [NeZero s] in
theorem axis_simple (i : Fin s) (d : ℤ) {R : Type} [CommRing R] (x : R) :
    axis (Decoder.simple i d) x = Decoder.simple i (d*x) := by
  apply entry_ext
  intro r
  change x ^ r.step * entry (Unitriangular.map (Int.castRingHom R) (Decoder.simple i d)) r = _
  rw [map_simple, entry_simple, entry_simple, Int.coe_castRingHom]
  split
  · rename_i h
    rw [← h, Root.step_simple, pow_one, mul_comm]
  · exact mul_zero _

theorem allowed_first (d : ℤ) : Fil.Allowed (Decoder.simple (top s) d) := by
  constructor
  · intro R _ x y
    rw [axis_simple, axis_simple, axis_simple, mul_add, Decoder.simple_add]
  · intro R _ x
    refine ⟨0, ?_⟩
    rw [axis_simple]
    have e : axis (pascal s) (0:R) = 1 := Unitriangular.scale_zero _
    rw [e]
    intro r hr
    have hh : Root.simple (top s) ≠ r := by
      rintro rfl
      apply hr
      change s-1+1=s
      have := NeZero.pos s
      omega
    rw [entry_simple, ite_eq_right hh, entry_one]

def direction (i : Fin s) (d : ℤ) :=
  if i = 0 then Decoder.simple (top s) d else pascal s

theorem allowed_direction (i : Fin s) (d : ℤ) : Fil.Allowed (direction i d) := by
  unfold direction
  split
  · exact allowed_first _
  · exact Fil.Allowed.pascal _

theorem lift_simple (i : Fin s) (d y : ℤ) :
    lift s d (Filiform.simple i y) = axis (direction i d) y := by
  unfold Filiform.simple direction
  split
  · rw [lift_A, axis_simple, Int.cast_id]
  · exact lift_B _ _

open Witt

theorem scale_exists (p : ℕ) [Fact p.Prime] (h : s ≤ p) :
    ∃ d : ℤ, (((d * (s-1).factorial : ℤ) : Witt.W p s (ZMod p))) = 1 := by
  have hc := (Fact.out : p.Prime).coprime_factorial_of_lt
    (show s-1 < p by have := NeZero.pos s; omega)
  obtain ⟨d,r,e⟩ := (hc.symm.pow_right s).isCoprime
  refine ⟨d, ?_⟩
  have hp : (p : Witt.W p s (ZMod p))^s = 0 := Witt.W.pow_s_eq_zero (by simp)
  have he := congrArg (Int.castRingHom (Witt.W p s (ZMod p))) e
  simpa only [map_pow, Int.cast_mul, Int.cast_natCast, Int.cast_pow, map_add, map_mul, map_one, map_natCast, Nat.cast_pow, hp, mul_zero,
    add_zero, Int.coe_castRingHom] using he

end ABCHeight.Filiform
