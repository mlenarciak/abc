import SquareDescent

/-!
# No four of the six linear forms have square product

The order of the six forms here is u, v, u+v, u-v, 2u+v, u+2v.
The proof does not require that u,v be coprime. The last theorem
also excludes twice a square in the even leg case.
-/

namespace FourMarks

variable {A B x y z d u v : ℕ}

/-- The extra point on the shape (1,3) has x = 3d. Every other
point would give a point on shape (8,1) by a quadratic identity. -/
theorem one_three (h : Ray 1 3 x y z d) (hne : x ≠ 3*d) : ¬IsSquare (x*y*z*d) := by
  intro hs
  let t := ((x:ℤ)-3*d).natAbs
  have ht : 0 < t := Int.natAbs_pos.mpr (by omega)
  have he : (x+d)^2 = t^2 + 8*(y*d) := by
    zify
    unfold t
    rw [Int.natCast_natAbs,sq_abs,h.ex]
    push_cast
    ring
  have ray : Ray 8 1 ((x+d)^2) (t^2) (x*z) (y*d) :=
    ⟨Nat.mul_pos h.hy h.hd,by positivity,he,by rw [h.ez,h.ex]; ring⟩
  apply no_point (by unfold Good; decide : Good 8 1) ray
  rw [show (x+d)^2*t^2*(x*z)*(y*d) = ((x+d)*t)^2*(x*y*z*d) by ring]
  exact (IsSquare.sq _).mul hs

private theorem avoid {m c : ℕ} (h : Good A B ∨ (A=1 ∧ B=3 ∧ x ≠ 3*d))
    (hr : Ray A B x y z d) (he : x*y*z*d=c^2*m) : ¬IsSquare m := by
  intro hm
  have hs : IsSquare (x*y*z*d) := he.symm ▸ (IsSquare.sq c).mul hm
  rcases h with hg|⟨rfl,rfl,hn⟩
  · exact no_point hg hr hs
  · exact one_three hr hn hs

def mark (u v : ℕ) : Fin 6 → ℕ := ![u,v,u+v,u-v,2*u+v,u+2*v]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem four_sets : ∀ S : Finset (Fin 6), S.card = 4 →
    S = {0,1,2,3} ∨
    S = {0,1,2,4} ∨
    S = {0,1,2,5} ∨
    S = {0,1,3,4} ∨
    S = {0,1,3,5} ∨
    S = {0,1,4,5} ∨
    S = {0,2,3,4} ∨
    S = {0,2,3,5} ∨
    S = {0,2,4,5} ∨
    S = {0,3,4,5} ∨
    S = {1,2,3,4} ∨
    S = {1,2,3,5} ∨
    S = {1,2,4,5} ∨
    S = {1,3,4,5} ∨
    S = {2,3,4,5} := by
  decide +kernel

set_option maxHeartbeats 1800000 in
/-- The assertion for every four-element subset of positions. -/
theorem no_four (hv : 0 < v) (hu : v < u) (S : Finset (Fin 6)) (h : S.card=4) :
    ¬IsSquare (∏ i ∈ S, mark u v i) := by
  rcases four_sets S h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    <;> rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    <;> simp [mark]
  · apply avoid (A := 1) (B := 1) (x := u) (y := u-v) (z := u+v)
      (d := v) (c := 1) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 1) (x := 2*u+v) (y := 2*u) (z := 2*(u+v))
      (d := v) (c := 2) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 1) (x := u+v) (y := u) (z := u+2*v)
      (d := v) (c := 1) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 2) (B := 1) (x := 2*u) (y := 2*(u-v)) (z := 2*u+v)
      (d := v) (c := 2) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 2) (x := u) (y := u-v) (z := u+2*v)
      (d := v) (c := 1) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 3) (x := 2*u+v) (y := 2*u) (z := 2*(u+2*v))
      (d := v) (c := 2) (Or.inr ⟨rfl,rfl,by omega⟩)
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 2) (x := 2*u) (y := u-v) (z := 2*(2*u+v))
      (d := u+v) (c := 2) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 3) (x := 3*u) (y := 2*(u-v)) (z := 6*(u+v))
      (d := u+2*v) (c := 6) (Or.inr ⟨rfl,rfl,by omega⟩)
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 2) (x := 2*(2*u+v)) (y := 3*u) (z := 6*(u+v))
      (d := u+2*v) (c := 6) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 3) (B := 3) (x := 9*u) (y := 6*(u-v)) (z := 6*(2*u+v))
      (d := u+2*v) (c := 18) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 3) (B := 1) (x := 2*u+v) (y := 2*(u-v)) (z := 2*(u+v))
      (d := v) (c := 2) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 2) (B := 1) (x := u+v) (y := u-v) (z := u+2*v)
      (d := v) (c := 1) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 1) (B := 2) (x := 2*(u+v)) (y := 2*u+v) (z := 2*(u+2*v))
      (d := v) (c := 2) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 3) (B := 3) (x := 2*u+v) (y := 2*(u-v)) (z := 2*(u+2*v))
      (d := v) (c := 2) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring
  · apply avoid (A := 3) (B := 3) (x := 3*(2*u+v)) (y := 3*(u-v)) (z := 9*(u+v))
      (d := u+2*v) (c := 9) (Or.inl (by unfold Good; decide))
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · ring

/-- The extra twisted product in the even case. -/
theorem no_twice (hv : 0 < v) (hu : v < u) :
    ¬IsSquare (2*u*v*(u-v)*(2*u+v)) := by
  apply avoid (A := 4) (B := 2) (x := 4*u) (y := 4*(u-v)) (z := 4*u+2*v)
    (d := v) (c := 4) (Or.inl (by unfold Good; decide))
  · exact ⟨hv,by omega,by omega,by omega⟩
  · ring

end FourMarks

#print axioms FourMarks.one_three
#print axioms FourMarks.no_four
#print axioms FourMarks.no_twice
