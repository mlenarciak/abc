import Mathlib.Tactic

namespace QCurveDescent

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

def mat (a b c d : ℚ) : Mat := !![a,b;c,d]
def rotation : Mat := mat 0 (-1) 1 0
def reflection : Mat := mat 1 0 0 (-1)

/-- The rational commutant of the integral quartic rotation consists of
Gaussian scalars. -/
theorem gaussian_commutant (a b c d : ℚ)
    (h : mat a b c d * rotation = rotation * mat a b c d) :
    c = -b ∧ d = a := by
  have h00 := congrArg (fun m : Mat => m 0 0) h
  have h01 := congrArg (fun m : Mat => m 0 1) h
  simp [mat, rotation, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  constructor <;> linarith

/-- Adding the reflection of the dihedral representation leaves only rational
scalars. This is the matrix calculation used to descend End⁰ of the restriction. -/
theorem dihedral_commutant (a b c d : ℚ)
    (rot : mat a b c d * rotation = rotation * mat a b c d)
    (ref : mat a b c d * reflection = reflection * mat a b c d) :
    mat a b c d = a • (1 : Mat) := by
  obtain ⟨hc, hd⟩ := gaussian_commutant a b c d rot
  have h01 := congrArg (fun m : Mat => m 0 1) ref
  simp [mat, reflection, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hb : b = 0 := by linarith
  subst b
  subst c
  subst d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

/-- Transpose is the Rosati involution for the descended product polarization. -/
theorem symmetric_gaussian_scalar (a b : ℚ)
    (h : (mat a b (-b) a).transpose = mat a b (-b) a) : b = 0 := by
  have h01 := congrArg (fun m : Mat => m 0 1) h
  simp [mat, Matrix.transpose_apply] at h01
  linarith

/-- Scalar twisting preserves the conjugation action on an endomorphism. -/
theorem twisting_adjoint {R : Type*} [Monoid R] (g z : Rˣ) (u : R)
    (hz : Commute (z : R) u) :
    ((g*z : Rˣ) : R)*u*(((g*z)⁻¹ : Rˣ) : R) = (g:R)*u*↑(g⁻¹) := by
  calc
    _ = (g:R)*((z:R)*u)*((↑(z⁻¹):R)*↑(g⁻¹)) := by simp [mul_assoc]
    _ = (g:R)*(u*z)*((↑(z⁻¹):R)*↑(g⁻¹)) := by rw [hz.eq]
    _ = (g:R)*u*↑(g⁻¹) := by simp [mul_assoc]

end QCurveDescent

#print axioms QCurveDescent.gaussian_commutant
#print axioms QCurveDescent.dihedral_commutant
#print axioms QCurveDescent.symmetric_gaussian_scalar
#print axioms QCurveDescent.twisting_adjoint
