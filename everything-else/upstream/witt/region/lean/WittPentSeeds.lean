import WittPentMixed
import WittPentPair

/-!
# Explicit low-coordinate polynomials for the two intervals

All costs here and below are in units of p in the original weights.
The variable z is D^p on either side of the positive chart.
-/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector MvPolynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime]

def z0 (p : ℕ) : MP k := X 0 ^ p
def lowU (p : ℕ) : MP k := X 1 + z0 p ^ 2
def lowV (p : ℕ) : MP k := X 1 - z0 p ^ 2

def leftW (p : ℕ) [Fact p.Prime] : MP k :=
  X 2 - z0 p ^p * X 1 ^p - (carry p (z0 p) (X 1) (lowV p)).coeff 0

def rightW (p : ℕ) : MP k := X 2 + z0 p ^p * X 1 ^p

def leftB (p : ℕ) [Fact p.Prime] : MP k :=
  (drop (drop (point p k)) - teichmuller p (z0 p ^p * X 1 ^p)).coeff 1 -
    z0 p ^(p^2)*X 2 ^p

def rightB (p : ℕ) [Fact p.Prime] : MP k :=
  (drop (drop (point p k)) + teichmuller p (z0 p ^p * X 1 ^p) +
    carry p (z0 p) (lowU p) (X 1)).coeff 1 + z0 p ^(p^2)*X 2 ^p

def targetB (p : ℕ) [Fact p.Prime] : MP k := rightB p + (lowU p * X 1)^(p^2)

omit [Fact p.Prime] in
lemma cost_z (p : ℕ) : Cost p 1 (z0 p : MP k) := by
  simpa only [Cost,z0,pow_zero,one_mul,mul_one] using
    (Box.var (k := k) p (by decide : 0 < 4)).pow p

omit [Fact p.Prime] in
lemma cost_one (p : ℕ) : Cost p 1 (X 1 : MP k) := by
  simpa only [Cost,pow_one,mul_one] using Box.var (k := k) p (by decide : 1 < 4)

omit [Fact p.Prime] in
lemma cost_two (p : ℕ) : Cost p p (X 2 : MP k) := by
  simpa only [Cost,sq] using Box.var (k := k) p (by decide : 2 < 4)

omit [Fact p.Prime] in
lemma cost_three (p : ℕ) : Cost p (p^2) (X 3 : MP k) := by
  simpa only [Cost,pow_succ'] using Box.var (k := k) p (by decide : 3 < 4)

omit [Fact p.Prime] in
lemma cost_lowU (p : ℕ) : Cost p 2 (lowU p : MP k) :=
  ((cost_one _).mono (by decide : 1 ≤ 2)).add ((cost_z _).pow _)

omit [Fact p.Prime] in
lemma cost_lowV (p : ℕ) : Cost p 2 (lowV p : MP k) :=
  ((cost_one _).mono (by decide : 1 ≤ 2)).sub ((cost_z _).pow _)

omit [Fact p.Prime] in
lemma cost_zp_one (p : ℕ) : Cost p (2*p) (z0 p ^p * X 1 ^p : MP k) :=
  (((cost_z _).pow _).mul ((cost_one _).pow _)).mono (by omega)

omit [Fact p.Prime] in
lemma cost_zp_two (p : ℕ) : Cost p (2*p^2) (z0 p ^(p^2) * X 2 ^p : MP k) :=
  (((cost_z _).pow _).mul ((cost_two _).pow _)).mono (by rw [sq]; omega)

omit [Fact p.Prime] in
lemma cost_rightW (p : ℕ) : Cost p (2*p) (rightW p : MP k) :=
  ((cost_two _).mono (by omega)).add (cost_zp_one _)

variable [CharP k p] [Infinite k]

lemma carry_small {U V : MP k} (hU : Cost p 2 U) (hV : Cost p 2 V) :
    Small (p*(2*p)) (carry p (z0 p) U V) := by
  have hz : Cost p 2 ((z0 p : MP k)^2) := (cost_z _).pow _
  have h := ((Box.teich hV).add (Box.teich hz)).sub (Box.teich hU)
  rw [show p*(2*p) = p*2*p by ring]
  exact h.tail

lemma cost_leftW : Cost p (2*p) (leftW p : MP k) := by
  have h := carry_small ((cost_one p).mono (by decide : 1 ≤ 2)) (cost_lowV (k := k) p) 0
  rw [pow_zero,mul_one] at h
  exact (((cost_two _).mono (by omega)).sub (cost_zp_one _)).sub h

end ABCHeight.WittArc.Pent
