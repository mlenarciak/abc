module

public import EqualEnergy
public import WireExact
import Mathlib.Tactic

/-!
Sharp leading width for every finite placement.
A common shell in a tensor power makes the sum inequality sharp
in every column. Its restriction is a shared label at all the sites.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Tilt.Sphere

open Real Finset
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K I : Type} [Field K] [Fintype I] {N m n : ℕ}

abbrev Legs (I : Type) (N : ℕ) := Option I → Fin (N+1)

def left (x : Legs I N) : ℕ := ∑ i : I, (x (some i)).val

def right (x : Legs I N) : ℕ := Fintype.card I * (x none).val

def corner (K : Type) [Field K] (I : Type) [Fintype I] (N m : ℕ) (x : Legs I N) : K :=
  if right x ≤ left x then (m:K)^(left x - right x) else 0

lemma equal_entry (i : Fin (N+1)) :
    corner K I N m (fun _ => i) = 1 := by
  simp [corner,left,right]

lemma corner_ne : corner K I N m ≠ 0 := by
  intro h
  have he := congrFun h (fun _ => 0)
  rw [equal_entry,Pi.zero_apply] at he
  exact one_ne_zero he

/-- Restrict every leg to the same shell in the tensor power. -/
theorem restrict_entry {S : Finset (Words N n)}
    (he : ∀ x ∈ S, ∀ y ∈ S, energy x = energy y)
    (x : Option I → ↥S) :
    shared (Option I) (↥S) K x =
      tpow (corner K I N m) n (fun j i => (x i).val j) := by
  rw [tpow_apply]
  by_cases hh : ∀ i j, x i = x j
  · have hc : x = fun _ => x none := funext (fun i => hh i none)
    rw [shared, ite_eq_left hh, hc]
    simp [equal_entry]
  · have hx : ∃ j, ¬ right (I := I) (fun i => (x i).val j) ≤ left (fun i => (x i).val j) := by
      by_contra! h
      have hy := identical (fun i => (x (some i)).val) (x none).val
        (fun i => he _ (x (some i)).property _ (x none).property) h
      have hu (i : Option I) : x i = x none := by
        cases i with
        | none => rfl
        | some i => exact Subtype.ext (hy i)
      exact hh (fun i j => (hu i).trans (hu j).symm)
    obtain ⟨j,hj⟩ := hx
    rw [shared, ite_eq_right hh]
    symm
    apply Finset.prod_eq_zero (mem_univ j)
    exact ite_eq_right hj

variable (P : ColdPrice K) (f : Option I → Plane)

theorem power_bound {S : Finset (Words N n)}
    (he : ∀ x ∈ S, ∀ y ∈ S, energy x = energy y)
    (hs : 0 < #S) :
    ↑(Flat.width (univ.image f) * log (#S : ℝ)) ≤
      P.val ((Layout.shared f (Fin (N+1))).pow n) (tpow (corner K I N m) n) := by
  let g (x : Option I → ↥S) (j : Fin n) (i : Option I) := (x i).val j
  have hh : (Layout.shared f (↥S)).Local
      ((Layout.shared f (Fin (N+1))).pow n) g := by
    intro s x y h j i hi
    exact congrArg (fun z : ↥S => z.val j) (h i hi)
  have := Finset.card_pos.mp hs
  let : Nonempty (↥S) := this.to_subtype
  have h := P.val_le_of_pull (T := tpow (corner K I N m) n)
    hh (restrict_entry (m := m) he)
  rw [P.val_shared, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

/-- The arithmetic tensor commands at least the full diagonal price. -/
theorem corner_lower :
    ↑(Flat.width (univ.image f) * log ((N:ℝ)+1)) ≤
      P.val (Layout.shared f (Fin (N+1))) (corner K I N m) := by
  have hw := P.width_nonneg _ (Finset.univ_nonempty.image f)
  have he := P.val_eq_real (Layout.shared f (Fin (N+1))) (corner_ne (K:=K) (m:=m))
  rw [he,WithBot.coe_le_coe]
  apply remove_poly hw
  intro n
  obtain ⟨S,hc,hs⟩ := shell N n
  have hp : (0:ℝ) < #S := by
    by_contra! h
    linarith only [hc, mul_nonpos_of_nonpos_of_nonneg h (by positivity :
      0 ≤ (n:ℝ)*N^2+1), show 0 < ((N:ℝ)+1)^n by positivity]
  have hl := log_le_log (by positivity) hc
  rw [log_mul hp.ne' (by positivity),log_pow] at hl
  have hh := power_bound (m := m) P f hs (by exact_mod_cast hp)
  rw [OAI.NumberTheory.ABC.HeightPrice.fee_pow he,WithBot.coe_le_coe] at hh
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hl]) hw) hh

#print axioms corner_lower

end ABCHeight.Tilt.Sphere
