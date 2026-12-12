import Mathlib.Tactic

/-!
Selected finite steps of the simultaneous and asymmetric window estimates.
The first two lemmas give the coordinate reversal and the
coefficient slope. The comparison lemmas use the upper bound from
the relation determinant as a hypothesis.
-/
namespace InteriorWindows

theorem reverse_identity {K : Type*} [Field K] (p x y D t L b : K)
    (ht : t ≠ 0) (hd : D ≠ 0) (hl : L ≠ 0)
    (hp : p = D*x+b+y) :
    p/t = D/(t*L) * (L/D*y) + b/t + D/t*x := by
  rw [hp]
  field_simp
  ring

theorem strip_slope (s a c ρ i j d : ℝ) :
    ρ + 2*j - (s-a)*i + a*(d-i) + c*i =
      ρ + 2*j - (s-c)*i + a*d := by ring

theorem independent (s L : ℝ) (hs : 3/4 ≤ s) (hl : 1/4 < L) :
    s/8+(1-s)*5/8-L < 0 := by linarith

theorem pressure (s : ℝ) (hs : 3/4 ≤ s) :
    2*s*(1-s) ≤ 3/8 := by nlinarith

theorem disjoint (Ti Tj Lj β wi wj : ℝ)
    (hg : Ti ≤ Tj-Lj) (hb : 0 < β)
    (hi : -Ti ≤ wi) (hj : wj ≤ -Tj+Lj-β) : wj < wi := by linarith

/-- The two endpoint slopes give an asymmetric width correction. -/
theorem trapezoid (a c d i₀ i₁ r H w : ℝ)
    (hi : i₁ ≤ d) (hr : r = i₁-i₀) (hc : c ≤ a)
    (hw : w ≤ H - a*d + (a-c)*(i₀+i₁)/2) :
    w ≤ H - c*d - (a-c)*r/2 := by
  linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hi),
    congrArg (fun z : ℝ => (a-c)*z) hr]

/-- The residue argument restricts the sum of the two slopes. -/
theorem slopes (s L threshold : ℝ) (hs : 3/4 ≤ s) (hL : threshold < L)
    (hx : L ≤ 2*s*(1-s)) : 3/4+threshold < s+L ∧ s+L ≤ 9/8 := by
  constructor
  · linarith
  · nlinarith [sq_nonneg (4*s-3)]

/-- At the two extremes of the V range, the two lower bounds
for the height dominate the determinant's strict upper bound. -/
theorem cancel (s a c L d r κ H w B μ : ℝ)
    (ht : r ≤ d)
    (hs : s = a+c+L) (hb : B ≤ L+c)
    (hw : w ≤ H-c*d-(a-c)*r/2)
    (hk : μ*κ ≤ w+((s+L)/2-B)*r)
    (hh : H+L*d < B*d+μ*κ) : False := by
  linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht),
    congrArg (fun z : ℝ => z*r) hs]

end InteriorWindows

#print axioms InteriorWindows.reverse_identity
#print axioms InteriorWindows.strip_slope
#print axioms InteriorWindows.independent
#print axioms InteriorWindows.pressure
#print axioms InteriorWindows.disjoint
#print axioms InteriorWindows.trapezoid
#print axioms InteriorWindows.slopes
#print axioms InteriorWindows.cancel
