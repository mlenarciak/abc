import QuadraticNormGap

/-!
Square factors of the radicand which also divide the rational
coordinate. The pair (x,y) is taken in the smaller order with
square root t. The original radicand is (d*t)^2.
-/

namespace QuadraticReturn

variable {m : ℤ} {t e f x y : ℝ} {d : ℤ}

theorem Pair.scale_root (h : Pair (d*t) e f) : Pair t e f := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a,b*d,by rw [ha]; push_cast; ring,by rw [hb]; push_cast; ring⟩

theorem overlap_seven (he : Pair (d*t) e f) (ht : t^2 = (m:ℝ)) (ht0 : 1 < t)
    (hu : e*f = -1) (hg : GeneratesNormOne (d*t) e f) (hd : 0 < d)
    (h : Primitive (d*t) (d*x) (d*y)) (hp : Pair t x y)
    (hl : 1 < |(d*x)*(d*y)|) (hs : |(d*x)*(d*y)| < (d*t)^2) (he1 : 1 < |e|) :
    (d:ℝ)^194 * ((d*t)^2)^15 ≤ |(d*x)*(d*y)|^112 * e^2 := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht1 : 0 < t := by linarith
  have hdt : (d*t)^2 = ((d^2*m:ℤ):ℝ) := by
    push_cast
    rw [mul_pow,ht]
  have hfree := (h.free he hdt (by positivity) hu hg hl hs).scale
  have hnorm : |(d*x)*(d*y)| = (d:ℝ)^2*|x*y| := by
    rw [mul_mul_mul_comm,←sq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hxy : 0 < |x*y| := by
    rw [hnorm] at hl
    exact pos_of_mul_pos_right (lt_trans (by norm_num) hl) (by positivity)
  have heq : (t^2)^15 ≤ |x*y|^112 * e^2 :=
    hfree.power_gap he.scale_root ht ht0 hu hp hxy he1 7 (by decide)
  rw [hnorm]
  calc
    _ = (d:ℝ)^224 * (t^2)^15 := by ring
    _ ≤ (d:ℝ)^224 * (|x*y|^112*e^2) := mul_le_mul_of_nonneg_left heq (by positivity)
    _ = _ := by ring

/-- For a continued fraction denominator bounded by C times
the square root of the radicand. -/
theorem overlap_cutoff {a m d C E : ℝ} (hm : 0 < m)
    (ha : 0 < a) (h : d^194 * m^15 ≤ a^112 * E^2)
    (hs : a^2 ≤ C^2 * m) :
    d^194 ≤ C^112 * E^2 * m^41 := by
  apply le_of_mul_le_mul_right _ (show 0 < m^15 by positivity)
  calc
    _ ≤ _ := h
    _ = (a^2)^56 * E^2 := by ring
    _ ≤ (C^2*m)^56 * E^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hs 56) (by positivity)
    _ = _ := by ring

/-- The factor 45 in the exponent comes from the two powers of
the unit and the forty-one powers of the radicand after squaring. -/
theorem benchmark_cutoff {m d C E x : ℝ} (hm : 0 < m)
    (h : d^194 ≤ C^112 * E^2 * m^41)
    (hE : E^2 ≤ 27^2 * x^2) (hm' : m^2 ≤ 170^2 * x) :
    d^388 ≤ C^224 * 27^4 * 170^82 * x^45 := by
  have hd : 0 ≤ d^194 := Even.pow_nonneg (show Even (194:ℕ) from ⟨97,rfl⟩) d
  have hc : 0 ≤ C^224 := Even.pow_nonneg (show Even (224:ℕ) from ⟨112,rfl⟩) C
  calc
    d^388 = (d^194)^2 := by ring
    _ ≤ (C^112 * E^2 * m^41)^2 := pow_le_pow_left₀ hd h 2
    _ = C^224 * (E^2)^2 * (m^2)^41 := by ring
    _ ≤ C^224 * (27^2 * x^2)^2 * (170^2 * x)^41 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE 2) hc)
        (pow_le_pow_left₀ (by positivity) hm' 41) (pow_nonneg (sq_nonneg m) _) (mul_nonneg hc (sq_nonneg _))
    _ = _ := by ring

end QuadraticReturn

#print axioms QuadraticReturn.overlap_seven
#print axioms QuadraticReturn.benchmark_cutoff
