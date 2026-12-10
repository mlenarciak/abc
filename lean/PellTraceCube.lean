import PellTraceSquareClass

namespace PellTraceCube

open PellTraceSquareClass

section Polynomial

variable {K : Type*} [CommRing K]

/-- Polynomial for A times the trace in the independent variables A,F. -/
def scaled (a f : K) : K :=
  a^10*f^16 + a^8*f^12*(5*f+4) + a^6*f^8*(10*f^2+11*f+6) +
  a^4*f^4*(10*f^3+9*f^2+7*f+4) + a^2*(5*f^4+f^3+f^2+f+1) + f-1

theorem scaled_eq (a r : K) : scaled a (1+a*r) = a*traceValue a r := by
  unfold scaled traceValue rows
  dsimp
  ring

def cubeApprox (a f : K) : K := a*f*(3*a^2*f^4+5*f+4)

def cubeRemainder (a f : K) : K :=
  9*a^6*f^8*(f-1)*(5*f-2) + a^4*f^4*(145*f^3-57*f^2-51*f+44) +
  27*a^2*(5*f^4+f^3+f^2+f+1) + 27*(f-1)

theorem cube_identity (a f : K) :
    27*scaled a f-a*f*(cubeApprox a f)^3 = cubeRemainder a f := by
  unfold scaled cubeApprox cubeRemainder
  ring

/-- The quotient of R T - R² + 1 by F⁴ on the family. -/
def shiftedQuotient (a f : K) : K :=
  a^8*f^12*(f-1) + a^6*f^8*(5*f^2-f-4) +
  a^4*f^4*(10*f^3+f^2-5*f-6) + a^2*(10*f^4-f^3-2*f^2-3*f-4) + 5*f-4

theorem shifted_norm (a r : K) :
    r*traceValue a r-r^2+1 = (1+a*r)^4 * shiftedQuotient a (1+a*r) := by
  unfold traceValue rows shiftedQuotient
  dsimp
  ring

theorem quotient_at_zero (a : K) : shiftedQuotient a 0 = -4*(a^2+1) := by
  unfold shiftedQuotient
  ring

/-- The two denominators of the rational parameter on a fixed trace. -/
def traceQuartic (w t : K) : K := w^4+6*w^2+4*t*w+t^2+1

def traceQuintic (w t : K) : K := w^5+10*w^3+10*t*w^2+5*(t^2+1)*w+t^3+2*t

theorem common_root_discriminant [IsDomain K] (w t : K)
    (h₄ : traceQuartic w t = 0) (h₅ : traceQuintic w t = 0) : t^2+4 = 0 := by
  have h : (t+2*w)*(t^2+2*t*w+2*w^2+2) = 0 := calc
    _ = traceQuintic w t-w*traceQuartic w t := by unfold traceQuartic traceQuintic; ring
    _ = 0 := by rw [h₄, h₅]; ring
  apply (sq_eq_zero_iff).mp
  rcases mul_eq_zero.mp h with h | h
  · calc
      (t^2+4)^2 = 16*traceQuartic w t +
          (t+2*w)*(t^3-2*t^2*w+4*t*w^2-8*t-8*w^3-48*w) := by unfold traceQuartic; ring
      _ = 0 := by rw [h₄,h]; ring
  · calc
      (t^2+4)^2 = (t^2+2*t*w+2*w^2+2)*(t^2-2*t*w+2*w^2+10)-4*traceQuartic w t := by
        unfold traceQuartic
        ring
      _ = 0 := by rw [h₄,h]; ring

end Polynomial

section Bounds

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

theorem cube_remainder_bounds (a f : K) (ha : 2 ≤ a) (hf : 5 ≤ f) :
    0 < cubeRemainder a f ∧ cubeRemainder a f < 54*a^6*f^10 := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ha
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hf
  constructor
  · unfold cubeRemainder
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold cubeRemainder
    ring_nf
    positivity

set_option maxHeartbeats 1500000 in
/-- Numerators of the two error bounds for the 25th root in the R coordinate. -/
theorem root25_certificates (s : K) (hs : 4 ≤ s) :
    25^25*s^9*scaled 2 (1+s) < 2^10*(25*s+16)^25 ∧
      (25*s^2+16*s-25)^25 < 25^25*s^34*(1+s)^16 := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hs
  constructor
  · apply sub_pos.mp
    unfold scaled
    ring_nf
    positivity
  · apply sub_pos.mp
    ring_nf
    positivity

end Bounds

/-- The signed cube-root approximation, with F times the error below 2/A. -/
theorem cube_root_gap (a f y : ℝ) (ha : 2 ≤ a) (hf : 5 ≤ f) (hy : 0 ≤ y)
    (hs : a*f*y^3 = 27*scaled a f) :
    0 < y-cubeApprox a f ∧ a*f*(y-cubeApprox a f) < 2 := by
  let C := cubeApprox a f
  have haPos : 0 < a := by linarith
  have hfPos : 0 < f := by linarith
  have hC : 3*a^3*f^5 ≤ C := by
    change _ ≤ a*f*(3*a^2*f^4+5*f+4)
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hcPos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hp : a*f*(y-C)*(y^2+y*C+C^2) = cubeRemainder a f := by
    change a*f*(y-cubeApprox a f)*(y^2+y*cubeApprox a f+(cubeApprox a f)^2) = _
    linear_combination hs + cube_identity a f
  have hE := cube_remainder_bounds a f ha hf
  have hgap : 0 < y-C := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ a*f) h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))) (hp ▸ hE.1)
  have h₁ : (3*a^3*f^5)^2 ≤ C^2 := pow_le_pow_left₀ (by positivity) hC 2
  have hyC : C ≤ y := by linarith only [hgap]
  have h₂ : C^2 ≤ y^2 := pow_le_pow_left₀ hcPos.le hyC 2
  have h₃ := mul_le_mul_of_nonneg_right hyC hcPos.le
  have hden : 27*a^6*f^10 ≤ y^2+y*C+C^2 := by nlinarith only [h₁,h₂,h₃]
  refine ⟨hgap, ?_⟩
  change a*f*(y-C) < 2
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < 27*a^6*f^10)).mp
  calc
    a*f*(y-C)*(27*a^6*f^10) ≤ a*f*(y-C)*(y^2+y*C+C^2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = cubeRemainder a f := hp
    _ < 2*(27*a^6*f^10) := by linarith only [hE.2]

/-- Exact crossover between the two search intervals at the first trace. -/
theorem first_trace_cutoff :
    (135270438 : ℕ)^41 ≤ 26*29^227 ∧ 26*29^227 < (135270439 : ℕ)^41 := by
  decide

/-- Eliminate proportional traces from two shifted norm congruences. -/
theorem common_divisor (d r s t h : ℤ)
    (h₁ : d ∣ r*t-r^2+1) (h₂ : d ∣ s*(h*t)-s^2+1) :
    d ∣ h*s*(r^2-1)-r*(s^2-1) := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  refine ⟨r*v-h*s*u, ?_⟩
  linear_combination r*hv - h*s*hu

/-- The two-index multiple is nonzero for positive integral digits and h > 1. -/
theorem common_multiple_ne_zero (r s h : ℤ) (hr : 2 ≤ r) (hs : 2 ≤ s) (hh : 1 < h) :
    h*s*(r^2-1)-r*(s^2-1) ≠ 0 := by
  intro he
  have hd : s ∣ r := ⟨r*s-h*(r^2-1), by linear_combination he⟩
  have hsr : s ≤ r := Int.le_of_dvd (by omega) hd
  have hr₂ : 0 < r^2-1 := by nlinarith [sq_nonneg (r-2)]
  have first : 0 < (h-1)*s*(r^2-1) := by
    exact mul_pos (mul_pos (by omega) (by omega)) hr₂
  have second : 0 ≤ (r-s)*(r*s+1) := mul_nonneg (by omega) (by positivity)
  nlinarith only [he, first, second]

end PellTraceCube
