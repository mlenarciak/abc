import WittTopPure
import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-! # The plane substitution cannot introduce degree in the highest slot -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial Finset Mesh WittVector
variable {k : Type*} [Field k] {p b h n m : ℕ} {P Q : MP k}
    [Fact p.Prime] [Infinite k]

omit [Infinite k] in
lemma flagSlots_point (p h : ℕ) [Fact p.Prime] :
    flagSlots p h k = point p (h+1) k := by
  ext1 i
  rw [flagSlots,WittVector.sum_coeff_eq_coeff_sum,point,coeff_init,coeff_mk]
  · simp only [singleSlot,coeff_mk]
    simp only [sum_ite_eq,mem_range]
  · intro j
    refine ⟨fun a b => Subtype.ext ?_⟩
    have H (t : ℕ) (ht : (singleSlot p t (X t : MP k)).coeff j ≠ 0) : j = t := by
      by_contra hn
      exact ht (ite_eq_right hn)
    exact (H _ a.property.2).symm.trans (H _ b.property.2)

omit [Infinite k] in
lemma plain_eval (hP : ∀ e ∈ P.support, Fits (h+1) e) (R Z : WittVector p k) :
    eval Z.coeff (translated h P R) = eval (Z+R).coeff P := by
  rw [translated_eval,flagSlots_point,read_point]
  apply eval_same hP
  intro i hi
  have he : truncate (h+1) (init (h+1) Z+R) = truncate (h+1) (Z+R) := by
    rw [map_add,truncate_init,map_add]
  exact congrArg (fun U : TruncatedWittVector p (h+1) k => U.coeff ⟨i,hi⟩) he

lemma plain_fits (P : MP k) (h : ℕ) (R : WittVector p k) :
    ∀ e ∈ (translated h P R).support, Fits (h+1) e := by
  have he : trim (h+1) (translated h P R) = translated h P R := by
    apply MvPolynomial.funext
    intro v
    rw [eval_trim,translated_eval,translated_eval,flagSlots_point]
    have hh := (point_small (p := p) (L := h+1) (k := k)).cut_eq v
    unfold readAt cut at hh
    rw [hh]
  rw [← he]
  exact fun _ hw => mem_trim _ _ hw

lemma plain_axis (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (R : WittVector p k) (v : ℕ → k) :
    axis h (translated h P R) v =
      Polynomial.taylor (((WittVector.mk p v)+R).coeff h - v h)
        (axis h P ((WittVector.mk p v)+R).coeff) := by
  apply Polynomial.funext
  intro t
  rw [axis_eval,Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,axis_eval]
  change eval (WittVector.mk p (update v h t)).coeff _ = _
  rw [plain_eval hP]
  apply eval_same hP
  intro i hi
  have hl (j : ℕ) (hj : j < i) :
      (WittVector.mk p (update v h t)).coeff j = (WittVector.mk p v).coeff j :=
    ite_eq_right (by omega : j ≠ h)
  have he := add_coeff_diff _ _ R i hl
  rw [coeff_mk,coeff_mk,update] at he
  rw [sub_eq_iff_eq_add.mp he,update]
  by_cases hh : i=h
  · simp only [hh,ite_true]; ring
  · simp [hh]

lemma plain_le (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (hw : ∀ e ∈ P.support, e h ≤ b) (R : WittVector p k) :
    ∀ e ∈ (translated h P R).support, e h ≤ b := by
  apply axis_forces_le
  intro v
  rw [plain_axis hP,Polynomial.natDegree_taylor]
  exact axis_bound hw _

end ABCHeight.WittArc.TopTerm
