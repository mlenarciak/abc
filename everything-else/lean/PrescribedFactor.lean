import Mathlib.Tactic

namespace PrescribedFactor

def discr (b : ℤ) := 64 - 27*(4*b+1)^2

/-- Write out the remaining term in the linear approximation at b. -/
theorem shift (b t : ℤ) :
    discr (b+t) = discr b - 216*(4*b+1)*t - 432*t^2 := by unfold discr; ring

/-- Lift the simple root b = 5 modulo 13 to every requested power. -/
theorem lift_root (k : ℕ) :
    ∃ b y z : ℤ, b = 5+13*z ∧ discr b = (13:ℤ)^(k+1)*y := by
  induction k with
  | zero => exact ⟨5,-911,0,by norm_num,by norm_num [discr]⟩
  | succ k ih =>
    obtain ⟨b,y,z,hb,hy⟩ := ih
    refine ⟨b+(13:ℤ)^(k+1)*(-y),
            (349+864*z)*y - 432*(13:ℤ)^k*y^2,
            z-(13:ℤ)^k*y, ?_, ?_⟩
    · rw [hb, pow_succ]
      ring
    · rw [shift, hy, hb]
      simp only [pow_succ]
      ring

/-- Change one digit so the quotient by the requested power is 1 modulo 13.
The second term in the valuation condition is a unit. -/
theorem exact_at_13 (k : ℕ) :
    ∃ b w : ℤ, discr b = (13:ℤ)^(k+1)*(1+13*w) := by
  obtain ⟨b,y,z,hb,hy⟩ := lift_root k
  refine ⟨b+(13:ℤ)^(k+1)*(1-y),
          (-349-864*z)*(1-y) - 432*(13:ℤ)^k*(1-y)^2, ?_⟩
  rw [shift, hy, hb]
  simp only [pow_succ]
  ring

/-- Congruences modulo 13^(k+2) preserve the exact prescribed valuation. -/
theorem exact_class (k : ℕ) (b w t : ℤ)
    (h : discr b = (13:ℤ)^(k+1)*(1+13*w)) :
    ∃ w' : ℤ, discr (b+(13:ℤ)^(k+2)*t) = (13:ℤ)^(k+1)*(1+13*w') := by
  refine ⟨w - 216*(4*b+1)*t - 432*(13:ℤ)^(k+2)*t^2, ?_⟩
  rw [shift, h]
  simp only [pow_succ]
  ring

def mazurList : List ℕ := [2,3,5,7,11,13,17,19,37,43,67,163]

/-- Count affine solutions plus the point at infinity on y²+y=x³−x (b=0). -/
def points (q : ℕ) : ℕ :=
  1 + ((List.range q).map (fun x =>
    ((List.range q).filter (fun y =>
       (y*y+y+x) % q == x^3 % q)).length)).sum

def defeats (q l : ℕ) : Bool :=
  let a := (q:ℤ)+1-points q
  decide (q ≠ l) && (List.range l).all (fun n =>
    decide (((n:ℤ)^2-a*n+q) % l ≠ 0))

theorem small_points : points 3 = 7 ∧ points 5 = 8 ∧ points 11 = 17 := by decide

theorem isolates_every_degree :
    mazurList.all (fun l => ([3,5,11] : List ℕ).any (fun q => defeats q l)) = true := by
  decide

end PrescribedFactor

#print axioms PrescribedFactor.exact_at_13
#print axioms PrescribedFactor.exact_class
#print axioms PrescribedFactor.small_points
#print axioms PrescribedFactor.isolates_every_degree
