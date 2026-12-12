import Mathlib

namespace PellTraceSquareClass

section Polynomial

variable {K : Type*} [CommRing K]

/-- Entries of the two rows of the four-digit continuant matrix. -/
def rows (a f : K) : (K × K) × (K × K) :=
  let u := 1 + a^2*f^3
  let v := 1 + a^2*f^4
  ((u^2 + a^2*f^2, a*(f*u+1)), (v*a*f^2+a*f^3, v))

def traceValue (a r : K) : K :=
  let f := 1+a*r
  let ((x,y),(z,w)) := rows a f
  (a*f^4+r)*(x^2+y^2) + 2*(x*z+y*w)

def approx (a f : K) : K :=
  8*a^4*f^8+4*a^2*f^4*(5*f+4)+15*f^2+4*f+8

def remainder (a f : K) : K :=
  8*a^4*f^6*(5*f-8)+a^2*f^2*(95*f^2-56*f-192)+64*(f-1)

/-- Completion of the square for the actual four-digit trace. -/
theorem trace_identity (a r : K) :
    64*a*traceValue a r = (a*approx a (1+a*r))^2 + remainder a (1+a*r) := by
  unfold traceValue rows approx remainder
  dsimp
  ring

/-- Taylor expansion through total degree four, valid modulo g^5. -/
theorem trace_mod_fifth (g a r : K) (hg : g^5 = 0) :
    traceValue (g*a) (g*r) = g*(r+9*a)+g^3*(30*a^3+26*a^2*r) := by
  have trunc (n : ℕ) (hn : 5 ≤ n) : g^n = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, hg, zero_mul]
  unfold traceValue rows
  dsimp
  ring_nf
  simp (disch := decide) only [trunc, zero_mul, add_zero]

end Polynomial

section Bounds

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

theorem remainder_bounds (a f : K) (ha : 2 ≤ a) (hf : 5 ≤ f) :
    0 < remainder a f ∧ remainder a f < 40*a^4*f^7 := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ha
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hf
  constructor
  · unfold remainder
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold remainder
    ring_nf
    positivity

theorem between_squares (a r : K) (ha : 2 ≤ a) (hr : 2 ≤ r) :
    (a*approx a (1+a*r))^2 < 64*a*traceValue a r ∧
      64*a*traceValue a r < (a*approx a (1+a*r)+1)^2 := by
  have hf : 5 ≤ 1+a*r := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hr)]
  have h := remainder_bounds a (1+a*r) ha hf
  have bound (f : K) (hf' : 5 ≤ f) : 40*a^4*f^7 < 2*(a*approx a f)+1 := by
    obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ha
    obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hf'
    apply sub_pos.mp
    unfold approx
    ring_nf
    positivity
  rw [trace_identity]
  exact ⟨by linarith only [h.1], by nlinarith only [h.2, bound (1+a*r) hf]⟩

end Bounds

/-- Uniform signed error after taking the positive square root. -/
theorem root_gap (a r y : ℝ) (ha : 2 ≤ a) (hr : 2 ≤ r) (hy : 0 ≤ y)
    (hs : a*y^2 = 64*traceValue a r) :
    0 < y-approx a (1+a*r) ∧ 2*a^2*(1+a*r)*(y-approx a (1+a*r)) < 5 := by
  let f := 1+a*r
  let B := approx a f
  have haPos : 0 < a := by linarith
  have hf : 5 ≤ f := by dsimp [f]; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hr)]
  have hfPos : 0 < f := by linarith
  have hB : 8*a^4*f^8 ≤ B := by
    change _ ≤ 8*a^4*f^8+4*a^2*f^4*(5*f+4)+15*f^2+4*f+8
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hB₀ : 0 ≤ B := le_trans (by positivity) hB
  have he : a^2*((y-B)*(y+B)) = remainder a f := by
    change a^2*((y-approx a (1+a*r))*(y+approx a (1+a*r))) = remainder a (1+a*r)
    linear_combination a*hs + trace_identity a r
  have hE := remainder_bounds a f ha hf
  have hgap : 0 < y-B := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h (add_nonneg hy hB₀)
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hn)) (he ▸ hE.1)
  refine ⟨hgap, ?_⟩
  change 2*a^2*f*(y-B) < 5
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < 8*a^4*f^7)).mp
  calc
    2*a^2*f*(y-B)*(8*a^4*f^7) = (a^2*(y-B))*(16*a^4*f^8) := by ring
    _ ≤ (a^2*(y-B))*(y+B) :=
      mul_le_mul_of_nonneg_left (by linarith only [hB, hgap]) (by positivity)
    _ = remainder a f := by rw [← he]; ring
    _ < 5*(8*a^4*f^7) := by linarith only [hE.2]

/-- Height cost of the common 29-power from the cubic congruence. -/
theorem common_factor_height (a r g : ℕ) (ha : g ≤ a) (hr : g ≤ r)
    (ht : g^3 ≤ r+9*a) : g^73 ≤ 10^16*(a^25*r^16) := by
  have h : g^4 ≤ 10*(a*r) := calc
    g^4 = g*g^3 := by ring
    _ ≤ g*(r+9*a) := Nat.mul_le_mul_left _ ht
    _ ≤ 10*(a*r) := by nlinarith only [Nat.mul_le_mul_right r ha, Nat.mul_le_mul_left a hr]
  calc
    g^73 = g^9*(g^4)^16 := by ring
    _ ≤ a^9*(10*(a*r))^16 := Nat.mul_le_mul (Nat.pow_le_pow_left ha 9) (Nat.pow_le_pow_left h 16)
    _ = 10^16*(a^25*r^16) := by ring

/-- No trace in the positive family has the squareclass of its first digit. -/
theorem nonsquare (a r n : ℤ) (ha : 2 ≤ a) (hr : 2 ≤ r) :
    a*traceValue a r ≠ n^2 := by
  intro hn
  let z := a*approx a (1+a*r)
  have ha₀ : 0 ≤ a := by omega
  have hr₀ : 0 ≤ r := by omega
  have hz : 0 ≤ z := by dsimp [z, approx]; positivity
  have h := between_squares a r ha hr
  change z^2 < 64*a*traceValue a r ∧ 64*a*traceValue a r < (z+1)^2 at h
  have he : 64*a*traceValue a r = (8*|n|)^2 := by
    rw [mul_assoc, hn, mul_pow, sq_abs]
    ring
  rw [he] at h
  have hn₀ : 0 ≤ 8*|n| := by positivity
  by_cases hb : 8*|n| ≤ z
  · exact (not_lt_of_ge (pow_le_pow_left₀ hn₀ hb 2)) h.1
  · have hb' : z+1 ≤ 8*|n| := by omega
    exact (not_lt_of_ge (pow_le_pow_left₀ (by linarith : 0 ≤ z+1) hb' 2)) h.2

theorem excludes_754 (h r q : ℤ) (ha : 2 ≤ 754*h^2) (hr : 2 ≤ r) :
    traceValue (754*h^2) r ≠ 754*q^2 := by
  intro he
  apply nonsquare (754*h^2) r (754*h*q) ha hr
  rw [he]
  ring

/-- All 841 pairs of residues are included. A sparse trace makes the
integer approximant a unit at 29 before the square factor of a is inserted. -/
theorem approx_unit_mod29 : ∀ a r : ZMod 29,
    traceValue a r = 0 → approx a (1+a*r) ≠ 0 := by decide

end PellTraceSquareClass
