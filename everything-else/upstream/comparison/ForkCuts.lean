module

public import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Function.Basic

/-! Any two different proper unordered cuts already differ on a triple. -/
@[expose] public section

namespace ABCHeight.Cuts

variable {ι : Type*} {A B : ι → Bool}

def ProperCut (A : ι → Bool) : Prop := ∃ i j, A i ≠ A j

private lemma first_two (ha : ProperCut A) {u v : ι} (h : A u = A v) (g : B u ≠ B v) :
    ∃ x y z, A x ≠ A y ∧ A y = A z ∧ B y ≠ B x ∧ B x = B z := by
  obtain ⟨i,j,hij⟩ := ha
  obtain ⟨x,hx⟩ : ∃ x, A x ≠ A u := by
    by_cases hi : A i = A u
    · exact ⟨j,by grind⟩
    · exact ⟨i,hi⟩
  by_cases hb : B x = B u
  · exact ⟨x,v,u,by grind⟩
  · have hv : B x = B v := by
      cases hu : B u <;> cases hv : B v <;> cases hbx : B x <;> grind
    exact ⟨x,u,v,hx,h,Ne.symm hb,hv⟩

/-- Two proper bipartitions which are neither equal nor opposite have
a restriction to three distinct sites where the first isolates x and
the second isolates y. -/
theorem distinguish_cuts (ha : ProperCut A) (hb : ProperCut B)
    (hd : A ≠ B) (ho : A ≠ fun i => !(B i)) :
    ∃ x y z, A x ≠ A y ∧ A y = A z ∧ B y ≠ B x ∧ B x = B z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ho
  have he : A j = B j := by
    change A j ≠ !(B j) at hj
    cases ha : A j <;> cases hb : B j <;> grind
  by_cases h : A i = A j
  · exact first_two ha h (by grind)
  · have he' : B i = B j := by
      cases hi' : A i <;> cases hj' : A j <;> cases hbi : B i <;> grind
    obtain ⟨x,y,z,h₁,h₂,h₃,h₄⟩ := first_two hb he' h
    exact ⟨y,x,z,h₃,h₄,h₁,h₂⟩

#print axioms distinguish_cuts
end ABCHeight.Cuts
