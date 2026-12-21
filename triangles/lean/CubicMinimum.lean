import CubicClasses
import MinimumTables

/-!
# Sharp minima of the squarefree part of the cubic factor

These bounds hold at every height. At the minimum the three reduced
square classes are forced. We make no assertion that the parameter
triples realizing those classes are unique.
-/

namespace FourMarks

open TriangleArticle (Family)
open TriangleKernel (F)
open FreshFactor (sf)
variable {X Y Z : ℕ}

theorem odd_at_bound (f : Family X Y Z) (hy : Y%2 = 1)
    (ht : sf (F (X^2) (Y^2)) ≤ 86258) :
    sf ((X^2+Y^2)/2)=17 ∧ sf (2*X^2+Y^2)=59 ∧ sf (X^2+2*Y^2)=43 ∧
    sf (F (X^2) (Y^2)) = 86258 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := (residues f).resolve_right (fun h => by have := h.1; omega)
  let A := (X^2+Y^2)/2
  let B := 2*X^2+Y^2
  let C := X^2+2*Y^2
  have ea : X^2+Y^2 = 2*A := by unfold A; omega
  have ma : A%24 = 17 := by unfold A; omega
  have mb : B%24 = 11 := h₂
  have mc : C%24 = 19 := h₃
  obtain ⟨hs,hf⟩ := combined f ea (show 2*X^2+Y^2 = 1*B by rw [one_mul])
    (show X^2+2*Y^2 = C from rfl) (by decide) (by omega) (by omega) (by omega)
  rw [one_mul] at hs
  have ha := (sf_residue (a := A) (by omega) (by omega)).trans ma
  have hb := (sf_residue (a := B) (by omega) (by omega)).trans mb
  have hc := (sf_residue (a := C) (by omega) (by omega)).trans mc
  obtain ⟨p,q,r⟩ := forced_odd hs f.eq (xy_coprime f) ha hb hc (by omega)
  exact ⟨p,q,r,by rw [hf,p,q,r]⟩

theorem even_at_bound (f : Family X Y Z) (hy : Y%2 = 0)
    (ht : sf (F (X^2) (Y^2)) ≤ 68945762) :
    sf (X^2+Y^2)=313 ∧ sf ((2*X^2+Y^2)/2)=241 ∧ sf (X^2+2*Y^2)=457 ∧
    sf (F (X^2) (Y^2)) = 68945762 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := (residues f).resolve_left (fun h => by have := h.1; omega)
  let A := X^2+Y^2
  let B := (2*X^2+Y^2)/2
  let C := X^2+2*Y^2
  have eb : 2*X^2+Y^2 = 2*B := by unfold B; omega
  have ma : A%24 = 1 := h₁
  have mb : B%24 = 1 := by unfold B; omega
  have mc : C%24 = 1 := h₃
  obtain ⟨hs,hf⟩ := combined f (show X^2+Y^2 = 1*A by rw [one_mul]) eb
    (show X^2+2*Y^2 = C from rfl) (by decide) (by omega) (by omega) (by omega)
  rw [one_mul] at hs
  have ha := (sf_residue (a := A) (by omega) (by omega)).trans ma
  have hb := (sf_residue (a := B) (by omega) (by omega)).trans mb
  have hc := (sf_residue (a := C) (by omega) (by omega)).trans mc
  obtain ⟨hA,hC,hB⟩ := nonsquares f
  obtain ⟨p,q,r⟩ := forced_even hs f.eq (xy_coprime f) ha hb hc
    (sf_squarefree _) (sf_squarefree _) (sf_squarefree _)
    (sf_nontrivial hA) (sf_nontrivial (hB _ eb)) (sf_nontrivial hC) (by omega)
  exact ⟨p,q,r,by rw [hf,p,q,r]⟩

theorem odd_minimum (f : Family X Y Z) (hy : Y%2=1) :
    86258 ≤ sf (F (X^2) (Y^2)) := by
  by_contra! h
  exact h.ne (odd_at_bound f hy h.le).2.2.2

theorem even_minimum (f : Family X Y Z) (hy : Y%2=0) :
    68945762 ≤ sf (F (X^2) (Y^2)) := by
  by_contra! h
  exact h.ne (even_at_bound f hy h.le).2.2.2

theorem global_minimum (f : Family X Y Z) : 86258 ≤ sf (F (X^2) (Y^2)) := by
  rcases Nat.mod_two_eq_zero_or_one Y with h|h
  · exact (by decide : 86258 ≤ 68945762).trans (even_minimum f h)
  · exact odd_minimum f h

theorem odd_attained : Family 5 3 4 ∧ sf (F (5^2) (3^2)) = 86258 := by
  have h : Family 5 3 4 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact ⟨h, (odd_at_bound h (by decide) (Nat.le_of_dvd (by decide) (sf_dvd _))).2.2.2⟩

theorem even_attained : Family 13 12 5 ∧ sf (F (13^2) (12^2)) = 68945762 := by
  have h : Family 13 12 5 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact ⟨h, (even_at_bound h (by decide) (Nat.le_of_dvd (by decide) (sf_dvd _))).2.2.2⟩

end FourMarks

#print axioms FourMarks.odd_at_bound
#print axioms FourMarks.even_at_bound
#print axioms FourMarks.odd_minimum
#print axioms FourMarks.even_minimum
#print axioms FourMarks.global_minimum
#print axioms FourMarks.odd_attained
#print axioms FourMarks.even_attained
