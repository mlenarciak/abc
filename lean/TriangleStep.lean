import Mathlib

namespace ABCFanout.TriangleStep

/-- Sorted input legs; the output legs are in odd, even order. -/
theorem step {x y z d N s : ℕ} (cp : x.Coprime y) (tri : x^2+y^2=z^2)
    (diff : y^2+d=x^2) (de : Odd d) (area : x*y=2*N*s^2) :
    d.Coprime (2*x*y*z) ∧ z.Coprime (x*y) ∧
    (d^2).Coprime (4*x*y*z^2) ∧
    (d^2)^2+(4*x*y*z^2)^2=(z^4+4*x^2*y^2)^2 ∧
    d^2*(4*x*y*z^2)=2*N*(2*s*z*d)^2 ∧
    d^2+(2*x*y)^2=(z^2)^2 ∧
    (z^2).Coprime (2*x*y) := by
  have sq := (cp.pow_left 2).pow_right 2
  have dy : d.Coprime (y^2) := by
    have := (Nat.coprime_add_self_left (m:=d) (n:=y^2)).mp (by rwa [add_comm, diff])
    exact this
  have dx : d.Coprime (x^2) := by
    rw [←diff, Nat.coprime_add_self_right]; exact dy
  have dz : d.Coprime (z^2) := by
    rw [←tri,←diff,show y^2+d+y^2=2*y^2+d by ring,Nat.coprime_add_self_right]
    exact (Nat.coprime_two_right.mpr de).mul_right dy
  have zy : (z^2).Coprime (y^2) := by rw [←tri,Nat.coprime_add_self_left]; exact sq
  have zx : (z^2).Coprime (x^2) := by rw [←tri,Nat.coprime_self_add_left]; exact sq.symm
  have down {a b : ℕ} (h : a.Coprime (b^2)) : a.Coprime b :=
    h.coprime_dvd_right (dvd_pow_self _ (by decide : 2≠0))
  have d2 := Nat.coprime_two_right.mpr de
  have dprod := ((d2.mul_right (down dx)).mul_right (down dy)).mul_right (down dz)
  have zprod := (down zx).mul_right (down zy)
  have zo : Odd (z^2) := by
    obtain ⟨j,hj⟩ := de
    refine ⟨y^2+j,?_⟩
    omega
  have eq : d^2+(2*x*y)^2=(z^2)^2 := by
    nlinarith only [congrArg (fun t : ℕ => t^2) tri,
      congrArg (fun t : ℕ => t*d) diff,congrArg (fun t : ℕ => t*y^2) diff,
      congrArg (fun t : ℕ => t*x^2) diff]
  refine ⟨dprod,(down zprod.symm).symm,?_,?_,?_,eq,?_⟩
  · have := (((d2.pow_right 2).mul_right (down dx)).mul_right (down dy)).mul_right dz
    exact this.pow_left 2
  · nlinarith only [congrArg (fun t : ℕ => t^2) eq,
      congrArg (fun t : ℕ => t*(2*x*y)^2) eq]
  · calc
      _ = (x*y)*(2*z*d)^2 := by ring
      _ = _ := by rw [area]; ring
  · exact ((Nat.coprime_two_right.mpr zo).mul_right (down zx)).mul_right (down zy)

#print axioms step
end ABCFanout.TriangleStep
