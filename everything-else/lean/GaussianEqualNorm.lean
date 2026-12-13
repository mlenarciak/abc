import Mathlib.Tactic

/-! Effective separation of the coordinates on the circle through a Gaussian
cofactor taking a Gaussian multiple of norm `p²` to `U+i`. -/

namespace GaussianEqualNorm

/-- An even integral point off the axes of a circle of even integral radius
has both coordinates of absolute value at most `m-2` and square at least
`4(m-1)`. The other coordinate being nonzero gives the strict upper bound. -/
theorem circleCoordinate {m k l : ℤ} (hm : 2 < m) (hm₂ : Even m)
    (hk₂ : Even k) (hl₂ : Even l) (hk : k ≠ 0) (hl : l ≠ 0)
    (hn : k^2 + l^2 = m^2) :
    |k| ≤ m - 2 ∧ 4 * (m-1) ≤ k^2 := by
  have cap (u v : ℤ) (hu : Even u) (hv : v ≠ 0) (h : u^2 + v^2 = m^2) :
      |u| ≤ m-2 := by
    have huLt : |u| < m := (sq_lt_sq₀ (abs_nonneg _) (by omega)).mp (by
      rw [sq_abs]; nlinarith [sq_pos_of_ne_zero hv])
    obtain ⟨e, he⟩ := hu
    obtain ⟨f, hf⟩ := hm₂
    rcases le_or_gt 0 u with hz | hz
    · rw [abs_of_nonneg hz] at *; omega
    · rw [abs_of_neg hz] at *; omega
  have hlcap := cap l k hl₂ hk (by linarith)
  have hlsq := (sq_le_sq₀ (abs_nonneg l) (by omega : 0 ≤ m - 2)).mpr hlcap
  rw [sq_abs] at hlsq
  exact ⟨cap k l hk₂ hl hn, by nlinarith⟩

/-- A coordinate obtained from a rotated point on the circle satisfies
the quantitative gap used for both real and imaginary parts. -/
theorem rotatedCoordinate {m p U k l Z : ℤ} (hm : 2 < m) (hp : 1 < p)
    (hU : 0 ≤ U) (hn : U^2 + 1 = m*p^2)
    (hk : 4*(m-1) ≤ k^2) (hl : |l| ≤ m-2) (hZ : m*Z = U*k+l) :
    m*p+(m-2)*(p-1) ≤ m*|Z| := by
  have hp2 : 1 ≤ p^2 := by nlinarith [sq_nonneg (p-1)]
  have hu' : (m-1)*p^2 ≤ U^2 := by nlinarith
  have hmul := mul_le_mul hu' hk (by omega : 0 ≤ 4*(m-1)) (sq_nonneg U)
  have hsq : (2*p*(m-1))^2 ≤ (U*|k|)^2 := by
    rw [mul_pow U, sq_abs]
    nlinarith only [hmul]
  have low := (sq_le_sq₀ (mul_nonneg (by omega : 0 ≤ 2*p) (by omega : 0 ≤ m-1))
    (mul_nonneg hU (abs_nonneg k))).mp hsq
  have htri := abs_add_le (m*Z) (-l)
  have heq : m*Z + -l = U*k := by linarith
  rw [heq, abs_mul, abs_mul, abs_neg, abs_of_nonneg hU,
    abs_of_nonneg (by omega : 0 ≤ m)] at htri
  nlinarith only [low, htri, hl]

/-- Let `A+iB` have norm `p²`, and let two odd-coordinate Gaussian
integers `a₀+ib₀` and `a+ib` have the same norm `m>2`. The first
maps to `U+i`. Nonzero dot product and determinant exclude the four
unit rotations of the first. Both coordinates of the second image
strictly exceed `p` in absolute value. -/
theorem coordinates_gt_prime {a₀ b₀ a b A B p m U : ℤ}
    (hm : 2 < m) (hp : 1 < p) (hU : 0 ≤ U)
    (ha₀ : Odd a₀) (hb₀ : Odd b₀) (ha : Odd a) (hb : Odd b)
    (h₀ : a₀^2+b₀^2=m) (h₁ : a^2+b^2=m) (hP : A^2+B^2=p^2)
    (hRe : A*a₀-B*b₀=U) (hIm : A*b₀+B*a₀=1)
    (hDot : a*a₀+b*b₀ ≠ 0) (hDet : b*a₀-a*b₀ ≠ 0) :
    p < |A*a-B*b| ∧ p < |A*b+B*a| := by
  let l := a*a₀+b*b₀
  let k := b*a₀-a*b₀
  have hme : Even m := by
    rw [← h₁, sq, sq]
    exact (ha.mul ha).add_odd (hb.mul hb)
  have hle : Even l := (ha.mul ha₀).add_odd (hb.mul hb₀)
  have hke : Even k := (hb.mul ha₀).sub_odd (ha.mul hb₀)
  have hkl : k^2+l^2=m^2 := calc
    _ = (a^2+b^2)*(a₀^2+b₀^2) := by dsimp [k,l]; ring
    _ = _ := by rw [h₀,h₁]; ring
  have hUp : U^2+1=m*p^2 := calc
    _ = (A*a₀-B*b₀)^2+(A*b₀+B*a₀)^2 := by rw [hRe,hIm]; ring
    _ = (a₀^2+b₀^2)*(A^2+B^2) := by ring
    _ = _ := by rw [h₀,hP]
  have hk := circleCoordinate hm hme hke hle hDet hDot hkl
  have hl := circleCoordinate hm hme hle hke hDot hDet (by linarith [hkl])
  have hx : m*(A*a-B*b) = U*l+(-k) := calc
    _ = (A*a₀-B*b₀)*l-(A*b₀+B*a₀)*k := by
      rw [← h₀]; dsimp [l,k]; ring
    _ = _ := by rw [hRe,hIm]; ring
  have hy : m*(A*b+B*a) = U*k+l := calc
    _ = (A*a₀-B*b₀)*k+(A*b₀+B*a₀)*l := by
      rw [← h₀]; dsimp [l,k]; ring
    _ = _ := by rw [hRe,hIm]; ring
  have lowerX := rotatedCoordinate hm hp hU hUp hl.2 (by simpa only [abs_neg] using hk.1) hx
  have lowerY := rotatedCoordinate hm hp hU hUp hk.2 hl.1 hy
  have strict : 0 < (m-2)*(p-1) := mul_pos (by omega) (by omega)
  constructor
  · exact lt_of_mul_lt_mul_left (by linarith [lowerX] : m*p < m*|A*a-B*b|) (by omega)
  · exact lt_of_mul_lt_mul_left (by linarith [lowerY] : m*p < m*|A*b+B*a|) (by omega)

end GaussianEqualNorm

#print axioms GaussianEqualNorm.circleCoordinate
#print axioms GaussianEqualNorm.rotatedCoordinate
#print axioms GaussianEqualNorm.coordinates_gt_prime
