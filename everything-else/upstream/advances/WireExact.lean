module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
public import OAI.NumberTheory.ABC.HeightPrice.Offers
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
Two sites suffice for the lower bound. We compare an invertible matrix
to a wire using the restriction calculus of OpenAI, openai/math 0a7d702,
as in ABC/Cost/StackBoundProof (Apache-2.0).
-/

@[expose] public section
noncomputable section

namespace ABCHeight.Tilt

open Real Matrix
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K I : Type} [Field K] [Fintype I]

def array (M : Matrix I I K) : I × I → K := fun (i,j) => M i j

variable (P : ColdPrice K) (A B : Plane)

lemma left_mul (M R : Matrix I I K) :
    P.val (Layout.wire A B I) (array (R*M)) ≤ P.val (Layout.wire A B I) (array M) := by
  refine P.val_le_of_pull_contract (.atom A I)
    (fun ((_,j),k) => (k,j)) (fun ((i,_),k) => R i k)
    ?_ (Layout.At.pure (s := A) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s p q ⟨⟨-,hj⟩,hk⟩
    exact ⟨hk,hj⟩
  · intro p q hpq
    change R p.1.1 p.2 = R q.1.1 q.2
    rw [hpq.1.1 rfl, hpq.2 rfl]
  · rintro ⟨i,j⟩
    simp only [array, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma pure_price (f g : I → K) :
    P.val (Layout.wire A B I) (fun u => f u.1 * g u.2) ≤ 0 := by
  refine P.val_pure_le_zero ?_ (fun _ => trivAV_le_one _)
  have h₁ : (Layout.wire A B I).At A (fun u => f u.1) :=
    fun p q h => congrArg f (h.1 rfl)
  have h₂ : (Layout.wire A B I).At B (fun u => g u.2) :=
    fun p q h => congrArg g (h.2 rfl)
  exact h₁.pure.mul h₂.pure

lemma matrix_price [Nonempty I] [DecidableEq I] {M : Matrix I I K} (hu : IsUnit M.det) :
    P.val (Layout.wire A B I) (array M) = ↑(dist A B * log (Nat.card I)) := by
  have he : array (1 : Matrix I I K) = wire I K := by
    funext x
    simp [array, Matrix.one_apply, wire]
  have h₁ := left_mul P A B M M⁻¹
  have h₂ := left_mul P A B 1 M
  rw [nonsing_inv_mul M hu, he] at h₁
  rw [mul_one, he] at h₂
  rw [le_antisymm h₂ h₁, P.val_wire, Flat.Cap.width_pair]

omit [Fintype I] in
lemma wire_sites :
    (Layout.wire A B I).supp ⊆ (↑({A,B} : Finset Plane) : Set Plane) := by
  rintro s ⟨p,q,h⟩
  by_contra hn
  simp at hn
  exact h ⟨fun he => (hn.1 he).elim, fun he => (hn.2 he).elim⟩

end ABCHeight.Tilt
