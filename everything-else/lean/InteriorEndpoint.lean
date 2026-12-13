import Mathlib.Tactic

/-!
The scalar part of the optimized trapezoid bound.  The finite matrix
ranks are checked separately over the rationals. The exceptional support
is treated here directly, including the obstruction to a smaller threshold.
-/

namespace InteriorEndpoint

noncomputable section

def Lstar : ℝ := 1/6 + Real.sqrt 2 / 10

def center : ℝ := Real.sqrt 2 / 2

def bound (u z L : ℝ) : ℝ := u^2 + (1-z+L)*(1-2*u)

def width (u z L r n : ℝ) : ℝ := (1-u^2)*n - (z/2-bound u z L)*r

def offset (x z : ℝ) : ℝ := x-2/5 - (Real.sqrt 2 - 1)*(z-16/15)

def choice (x z : ℝ) : ℝ := center + 5/4 * min (offset x z) 0

def six (x y : ℝ) : ℝ := max 0 (4-6*y) + max x (6*x-2) + 3*(y-x)

theorem sqrt_two : 707/500 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 283/200 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem envelope (s L u : ℝ) (hu : 1/2 < u) (hL : Lstar < L) :
    s*u^2+(1-s)*(1-u)^2 < bound u (s+L) Lstar := by
  unfold bound
  linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hL)]

theorem outer (z x : ℝ) (hz : z ≤ 9/8) (hx : Lstar ≤ x) :
    bound (29/50) z Lstar ≤ x := by
  unfold bound Lstar at *
  linarith [sqrt_two.1]


theorem center_eq (x z : ℝ) :
    bound center z Lstar = x - offset x z := by
  unfold bound center Lstar offset
  linarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem choice_bounds (x z : ℝ) (hx : 19/50 ≤ x) (hz : z ≤ 9/8) :
    16/25 ≤ choice x z ∧ choice x z ≤ center ∧ center ≤ 177/250 := by
  obtain ⟨hl, hh⟩ := sqrt_two
  have ht : -(9/200) ≤ offset x z := by
    unfold offset
    linarith [mul_nonneg (show 0 ≤ Real.sqrt 2 - 1 by linarith) (sub_nonneg.mpr hz)]
  have hm : -(9/200) ≤ min (offset x z) 0 := le_min ht (by norm_num)
  unfold choice center
  refine ⟨?_, ?_, ?_⟩ <;> linarith [min_le_right (offset x z) 0]

theorem middle (x z : ℝ) (hx : 19/50 ≤ x) (hz : z ≤ 9/8)
    (hl : 3/4 + Lstar ≤ z) : bound (choice x z) z Lstar ≤ x := by
  have hu := (choice_bounds x z hx hz).1
  have hc : 707/1000 ≤ center := by unfold center; linarith [sqrt_two.1]
  have hid : bound (choice x z) z Lstar = x - offset x z +
      (choice x z-center)*(choice x z+center-2*(1-z+Lstar)) := by
    rw [← center_eq x z]
    unfold bound
    ring
  have hp := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (choice_bounds x z hx hz).2.1)
    (show 0 ≤ choice x z+center-2*(1-z+Lstar)-4/5 by linarith)
  have he : choice x z - center ≤ 5/4*offset x z := by
    unfold choice
    linarith [min_le_left (offset x z) 0]
  linarith



theorem six_lower (x y : ℝ) :
    6/5 + 2*|x-2/5| + 3*|y-2/3| ≤ six x y := by
  unfold six
  have ha := le_max_left (0:ℝ) (4-6*y)
  have hb := le_max_right (0:ℝ) (4-6*y)
  have hc := le_max_left x (6*x-2)
  have hd := le_max_right x (6*x-2)
  rcases le_total x (2/5) with hx|hx <;> rcases le_total y (2/3) with hy|hy
  · rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith

theorem choice_diff (x y : ℝ) :
    center - choice x (x+y) ≤ 5/4*(|x-2/5|+|y-2/3|) := by
  obtain ⟨hl, hh⟩ := sqrt_two
  have hp : -( |x-2/5|+|y-2/3| ) ≤ offset x (x+y) := by
    unfold offset
    linarith [
      mul_nonneg (show 0 ≤ 2-Real.sqrt 2 by linarith)
        (sub_nonneg.mpr (neg_le_abs (x-2/5))),
      mul_nonneg (show 0 ≤ Real.sqrt 2 - 1 by linarith)
        (sub_nonneg.mpr (le_abs_self (y-2/3))),
      mul_nonneg (show 0 ≤ Real.sqrt 2 - 1 by linarith) (abs_nonneg (x-2/5)),
      mul_nonneg (show 0 ≤ 2-Real.sqrt 2 by linarith) (abs_nonneg (y-2/3))]
  unfold choice
  have hm : -(|x-2/5|+|y-2/3|) ≤ min (offset x (x+y)) 0 :=
    le_min hp (by linarith [abs_nonneg (x-2/5), abs_nonneg (y-2/3)])
  linarith



theorem center_width (z : ℝ) :
    width center z Lstar 6 4 = 6/5 + (12*center-9)*(z-16/15) := by
  unfold width bound center Lstar
  linarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem exceptional (x y : ℝ) (hx : 19/50 ≤ x) (hz : x+y ≤ 9/8)
    (hl : 3/4 + Lstar ≤ x+y) :
    width (choice x (x+y)) (x+y) Lstar 6 4 ≤ six x y := by
  obtain ⟨hu,hu',hc⟩ := choice_bounds x (x+y) hx hz
  have hc' : 707/1000 ≤ center := by unfold center; linarith [sqrt_two.1]
  have hid : width (choice x (x+y)) (x+y) Lstar 6 4 =
      width center (x+y) Lstar 6 4 + (choice x (x+y)-center)*
        (2*(choice x (x+y)+center)-12*(1-(x+y)+Lstar)) := by
    unfold width bound
    ring
  have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu')
    (show 0 ≤ 2*(choice x (x+y)+center)-12*(1-(x+y)+Lstar)+1 by linarith)
  have he := mul_nonpos_of_nonpos_of_nonneg
    (show 12*center-9 ≤ 0 by linarith)
    (show 0 ≤ (x+y-16/15)+(|x-2/5|+|y-2/3|) by
      linarith [neg_le_abs (x-2/5), neg_le_abs (y-2/3)])
  have ht := mul_nonneg (show 0 ≤ 12*center-9+3/5 by linarith)
    (add_nonneg (abs_nonneg (x-2/5)) (abs_nonneg (y-2/3)))
  linarith [six_lower x y, center_width (x+y), choice_diff x y,
    abs_nonneg (x-2/5), abs_nonneg (y-2/3)]



theorem convex (u v t z L r n w : ℝ) (hr : n ≤ r) (ht : u ≤ t)
    (ht' : t ≤ v) (hu : u < v)
    (ha : width u z L r n ≤ w) (hb : width v z L r n ≤ w) :
    width t z L r n ≤ w := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  have hlo := sub_nonneg.mpr ht
  have hhi := sub_nonneg.mpr ht'
  have h₁ := mul_nonneg hhi (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg hlo (sub_nonneg.mpr hb)
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu.le))
    (mul_nonneg hlo hhi)
  unfold width bound at *
  linarith

theorem obstruction (L u : ℝ) (hl : L < Lstar) (hu : 1/2 < u)
    (hb : bound u (16/15) L ≤ 2/5) : 6/5 < width u (16/15) L 6 4 := by
  have he : bound u (16/15) Lstar < bound u (16/15) L := by
    unfold bound
    linarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]
  have hc : bound center (16/15) Lstar = 2/5 := by
    rw [center_eq (2/5)]
    unfold offset
    ring
  have hp : center ≤ u → False := by
    intro ht
    have hh : 0 ≤ u+center-2*(1-16/15+Lstar) := by
      unfold center Lstar
      linarith [sqrt_two.1]
    unfold bound at *
    linarith [mul_nonneg (sub_nonneg.mpr ht) hh]

  have hlt : u < center := lt_of_not_ge hp
  have hh : 0 ≤ 12*(1-16/15+Lstar)-2*(u+center) := by
    unfold center Lstar at *
    linarith [sqrt_two.2]
  have hw := center_width (16/15)
  unfold width bound at *
  linarith [mul_nonneg (sub_nonneg.mpr hlt.le) hh]

theorem large (r n w u : ℝ) (hr : 18 ≤ r) (hd : n*(n-1) ≤ 2*(r-1)*w)
    (hu : u = 29/50 ∨ u = 16/25 ∨ u = 177/250) :
    width u (529/500) (77/250) r n ≤ w := by
  apply le_of_mul_le_mul_right _ (show 0 < r-1 by linarith)
  have hc : (2*(1-u^2)*(r-1)+1)^2 ≤
      8*(529/1000-bound u (529/500) (77/250))*r*(r-1) := by
    unfold bound
    rcases hu with rfl|rfl|rfl <;> nlinarith [sq_nonneg (r-18)]
  unfold width
  linarith [sq_nonneg (2*n - (2*(1-u^2)*(r-1)+1))]

end

end InteriorEndpoint

#print axioms InteriorEndpoint.sqrt_two
#print axioms InteriorEndpoint.envelope
#print axioms InteriorEndpoint.outer
#print axioms InteriorEndpoint.center_eq
#print axioms InteriorEndpoint.choice_bounds
#print axioms InteriorEndpoint.middle
#print axioms InteriorEndpoint.six_lower
#print axioms InteriorEndpoint.choice_diff
#print axioms InteriorEndpoint.center_width
#print axioms InteriorEndpoint.exceptional
#print axioms InteriorEndpoint.convex
#print axioms InteriorEndpoint.obstruction
#print axioms InteriorEndpoint.large
