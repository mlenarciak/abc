import WittTopAxis
import Mathlib.Algebra.Polynomial.Taylor

/-! # Triangular movement on the unit group and exact leading coefficient transport -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial WittVector Mesh
variable {k : Type*} [Field k] {p b j h n : ℕ} {P Q : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

omit [Infinite k] in
lemma move_diff (D W Z : WittVector p k) (t : ℕ)
    (h : ∀ i < t, W.coeff i = Z.coeff i) :
    (move D W).coeff t - (move D Z).coeff t = W.coeff t - Z.coeff t := by
  let V := 1 + p*D
  have hv : V.coeff 0 = 1 := by
    change (constantCoeff : WittVector p k →+* k) (1+p*D) = 1
    rw [map_add,map_one,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,add_zero]
  have hw := sub_low_zero W Z t h
  have hh : move D W - move D Z = (W-Z)*V := by
    unfold move V
    ring
  have hl : ∀ i < t, (move D W).coeff i = (move D Z).coeff i := by
    apply low_eq_of_sub_zero
    rw [hh]
    intro i hi
    rw [mul_lead_coeff _ _ _ (fun j hj => hw j (lt_trans hj hi)) hv,hw i hi]
  rw [← sub_coeff_eq _ _ _ hl,hh,mul_lead_coeff _ _ _ hw hv,sub_coeff_eq _ _ _ h]

omit [Infinite k] in
lemma move_slot (v : ℕ → k) (h : ℕ) (u : k) :
    ∀ i < h+1, (move (singleSlot p h u) (WittVector.mk p v)).coeff i =
        update v h (v h + u) i := by
  let D := singleSlot p h u
  let W := WittVector.mk p v
  intro i hi
  have hl (j : ℕ) (hj : j < i) : D.coeff j = (0 : WittVector p k).coeff j := by
    unfold D; rw [singleSlot,coeff_mk,ite_eq_right (by omega : j ≠ h),WittVector.zero_coeff]
  have he := move_diff W D 0 i hl
  have ha : move W D = move D W := by unfold move; ring
  have hb : move W 0 = W := by simp [move]
  rw [ha,hb,zero_coeff,sub_zero] at he
  rw [sub_eq_iff_eq_add.mp he]
  change (if i=h then u else 0)+v i = _
  by_cases hh : i=h
  · simp [update,hh,add_comm]
  · simp [update,hh]

omit [Infinite k] in
lemma move_last (v : ℕ → k) (D : WittVector p k) (h : ℕ) (u : k) :
    ∀ i < h+1, (move D (WittVector.mk p (update v h u))).coeff i =
        update (move D (WittVector.mk p v)).coeff h
          (u+((move D (WittVector.mk p v)).coeff h-v h)) i := by
  intro i hi
  have hl (j : ℕ) (hj : j < i) :
      (WittVector.mk p (update v h u)).coeff j = (WittVector.mk p v).coeff j :=
    ite_eq_right (by omega : j ≠ h)
  have he := move_diff D _ _ i hl
  rw [coeff_mk,coeff_mk,update] at he
  rw [sub_eq_iff_eq_add.mp he,update]
  by_cases hh : i=h
  · simp only [hh,ite_true]; ring
  · simp [hh]

lemma act_axis (H : Box (h+1) p n P) (D : WittVector p k) (v : ℕ → k) :
    axis h (act (h+1) D P) v =
      Polynomial.taylor ((move D (WittVector.mk p v)).coeff h - v h)
        (axis h P (move D (WittVector.mk p v)).coeff) := by
  apply Polynomial.funext
  intro x
  rw [axis_eval,Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,axis_eval]
  change eval (WittVector.mk p (update v h x)).coeff _ = _
  rw [act_eval H]
  exact eval_same (fun _ hw => (H _ hw).1) (move_last v D h x)

lemma axis_sub (P Q : MP k) (h : ℕ) (v : ℕ → k) :
    axis h (P-Q) v = axis h P v - axis h Q v := by
  apply Polynomial.funext
  intro x
  rw [axis_eval,Polynomial.eval_sub,axis_eval,axis_eval,map_sub]

omit [Infinite k] in
lemma taylor_top {L : Polynomial k} (H : L.natDegree ≤ b) (x : k) :
    (Polynomial.taylor x L).coeff b = L.coeff b := by
  rcases H.eq_or_lt with he|hl
  · rw [← he,Polynomial.coeff_taylor_natDegree,Polynomial.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Polynomial.natDegree_taylor])]

lemma move_slice (H : Box (h+1) p n P) (D : WittVector p k) (v : ℕ → k)
    (hb : ∀ e ∈ P.support, e h ≤ b) :
    eval v (slice h b (act (h+1) D P)) = eval (move D (WittVector.mk p v)).coeff (slice h b P) := by
  rw [← axis_coeff,← axis_coeff,act_axis H,taylor_top (axis_bound hb _)]

end ABCHeight.WittArc.TopTerm
