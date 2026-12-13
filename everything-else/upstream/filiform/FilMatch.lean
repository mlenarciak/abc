module

public import FilShear

/-!
Input, output and central moves for the thin boxes. The projection
onto the scalar axis is controlled independently of the size of the
other coordinates.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real OAI.NumberTheory.ABC.Transport.BoxAux
open OAI.NumberTheory.ABC.Transport (Match)

variable {s : ℕ} {Y X L d : ℝ} {a : Mask s}

structure Small (Y K : ℝ) (a : Mask s) : Prop where
  col : Size Y K a.col
  z : |(a.z:ℝ)| ≤ exp (Y+K)

theorem Box.match_right (sc : Scales s L d) (hy : 0 ≤ Y) (ha : Small Y (-2*d) a) :
    Match (fun g : Box s Y => g.val * a) Box.val (exp (-(d/2))) := by
  apply Box.match_of_displacement sc
  · exact (mul_left_injective a).comp Box.val_injective
  intro g r
  cases r with
  | none =>
    simp only [entry,z_mul,Int.cast_add,add_sub_cancel_left,weight,Nat.cast_one,one_mul]
    exact ha.z.trans (exp_le_exp.mpr (by linarith only [sc.d_nonneg, Nat.cast_nonneg (α:=ℝ) s]))
  | some i =>
    simp only [entry,col_mul,Pi.add_apply,Int.cast_add,add_sub_cancel_left,weight,
      Nat.cast_add,Nat.cast_one]
    exact (ha.col.move g.z_size hy i).trans (exp_le_exp.mpr (by
      nlinarith only [sc.d_ge, sc.s_ge]))

theorem Box.match_center [NeZero s] (hs : 1000 ≤ s) (hL : (s:ℝ)^4 ≤ L)
    (y : ℤ) (hy : |(y:ℝ)| ≤ exp (L/2)) :
    Match (fun g : Box s L => g.val) (fun g => center s y * g.val)
      (exp (-L/(16*s))) := by
  let d : ℝ := L/(8*s)
  have sc := Scales.of_ge hs hL
  have hc : Small L (-2*d) (center s y) := by
    constructor
    · intro i
      change |(spike (top s) y i:ℝ)| ≤ _
      rw [spike]
      split
      · refine hy.trans (exp_le_exp.mpr ?_)
        have hdi : 8000*d ≤ L := sc.large_gap
        have hdn : 0 ≤ d := sc.d_nonneg
        nlinarith only [hdi, hdn, mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) sc.L_nonneg]
      · simp; positivity
    · change |((0:ℤ):ℝ)| ≤ _
      simp; positivity
  rw [show -L/(16*(s:ℝ)) = -(d/2) by unfold d; ring]
  simpa only [center_comm] using (Box.match_right sc sc.L_nonneg hc).symm

theorem Box.far_match (hs : 1000 ≤ s)
    (hx : (s:ℝ)^4 ≤ X) (hy : (s:ℝ)^4 ≤ Y/2)
    (gap : (1 + 1/(8*(s:ℝ)))*X ≤ Y) (a : Box s X) :
    Match (fun u : Box s Y => a.val*u.val) (fun u => u.val) (exp (-Y/(32*s))) := by
  let d := Y/2/(8*s)
  have sc : Scales s (Y/2) d := Scales.of_ge hs hy
  have h0 := (Scales.of_ge hs hx).L_nonneg
  have hxy : X ≤ Y := (le_mul_of_one_le_left h0 (le_add_of_nonneg_right
    (by positivity : 0 ≤ 1/(8*(s:ℝ))))).trans gap
  have sp : 0 < (s:ℝ) := by linarith only [sc.s_ge]
  have hg : X-Y ≤ -(3*d/2) := by
    unfold d
    field_simp at gap ⊢
    nlinarith only [gap, h0, hxy, mul_le_mul_of_nonneg_right sc.s_ge (sub_nonneg.mpr hxy)]
  rw [show -Y/(32*(s:ℝ)) = -(d/2) by unfold d; ring]
  apply Box.match_of_displacement sc
  · exact (mul_right_injective a.val).comp Box.val_injective
  intro g r
  cases r with
  | none =>
    simp only [entry,z_mul,Int.cast_add,add_sub_cancel_right,weight,Nat.cast_one,one_mul]
    exact a.z_size.trans (exp_le_exp.mpr (by linarith only [hg,sc.d_nonneg,sc.s_ge]))
  | some i =>
    have hh := g.col_size.bend a.z_size h0 (show (0:ℝ) ≤ 0 from le_rfl) (by linarith only [hxy])
    have hv := (a.col_size.grow hxy).mono
      (show 0 + X - Y ≤ 0+(s:ℝ)^2+s+s*0+X-Y by nlinarith [sc.s_ge])
    have he := (hv.add hh) i
    simp only [bend, Pi.sub_apply,Pi.add_apply, Int.cast_add,Int.cast_sub,← add_sub_assoc] at he
    simp only [entry,col_mul,Pi.add_apply,Int.cast_add,weight,Nat.cast_add,Nat.cast_one]
    exact he.trans (exp_le_exp.mpr (by nlinarith only [sc.d_ge,sc.s_ge,hg]))

end ABCHeight.Filiform
