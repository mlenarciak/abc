module
public import JointHigher
import all JointHigher
import all JointClips
import all JointLaw
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open Finset Real Maximum

variable {P : Law}

def first (a x y : ℝ) :=
  max (x+y) 0 + 3*(max (-x-a) 0 - max (min (-x-a) (-(x+y))) 0)

def gain (J : ℕ) (x y : ℝ) :=
  first 1.08998 x y + 3 * ∑ e ∈ Icc 2 J, credit e x y

lemma clip_id (a x y : ℝ) :
    max (-x-a) 0 - max (min (-x-a) (-(x+y))) 0 = shoulder a y x := by
  unfold shoulder
  rcases le_total y a with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left (le_max_right ..),
      min_eq_left (by linarith : -x-a ≤ -(x+y)),sub_self]
  rw [max_eq_left (sub_nonneg.mpr h),min_eq_right (by linarith : -(x+y) ≤ -x-a)]
  rcases le_total (x+y) 0 with hz|hz
  · rw [max_eq_left (neg_nonneg.mpr hz),max_eq_left (by linarith : 0 ≤ -x-a),
      min_eq_left (by linarith : y-a ≤ -x-a)]
    ring
  rw [max_eq_right (neg_nonpos.mpr hz),sub_zero,min_eq_right
    (max_le (by linarith) (sub_nonneg.mpr h))]

lemma above {a x : ℝ} (hx : a ≤ x) (y : ℝ) :
    max (x+y) 0 + shoulder a x y = max (x-a) 0 + max (a+y) 0 := by
  unfold shoulder
  rw [max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total 0 (a+y) with h|h
  · rw [max_eq_right (by linarith : -y-a ≤ 0),min_eq_right (by linarith : 0 ≤ x-a),
      max_eq_left h,max_eq_left (by linarith : 0 ≤ x+y)]
    ring
  rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -y-a)]
  rcases le_total 0 (x+y) with h'|h'
  · rw [max_eq_left h',min_eq_right (by linarith : -y-a ≤ x-a)]
    ring
  rw [max_eq_right h',min_eq_left (by linarith : x-a ≤ -y-a)]
  ring

lemma shoulder_zero {a x : ℝ} (hx : x ≤ a) (y : ℝ) : shoulder a x y = 0 := by
  rw [shoulder,max_eq_right (sub_nonpos.mpr hx),min_eq_left (le_max_right ..)]

lemma mid_id {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    max (x+y) 0 + shoulder a x y + shoulder a y x =
      max (x-a) 0 + max (y-a) 0 + middle a x y := by
  unfold middle
  rcases le_total x a with hx|hx <;> rcases le_total y a with hy|hy
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy),
      min_eq_left hx,min_eq_left hy,shoulder_zero hx,shoulder_zero hy]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hx),min_eq_left hx,min_eq_right hy,shoulder_zero hx,
      add_zero,add_comm x y,above hy,zero_add,add_comm a x]
  · rw [max_eq_right (sub_nonpos.mpr hy),min_eq_right hx,min_eq_left hy,shoulder_zero hy,
      above hx]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hy),min_eq_right hx,min_eq_right hy,
      above hx,max_eq_left (sub_nonneg.mpr hx),max_eq_left (by linarith : 0 ≤ a+y),
      max_eq_left (by linarith : 0 ≤ a+a)]
    unfold shoulder
    rw [max_eq_right (by linarith : -x-a ≤ 0),min_eq_right (le_max_right ..)]
    ring

lemma first_identity {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    first a x y = max (x-a) 0 + max (y-a) 0 + middle a x y +
        2*shoulder a y x - shoulder a x y := by
  rw [first,clip_id]
  linarith only [mid_id ha x y]

lemma first_floor (h : Good P) :
    0.05674 ≤ P (first 1.08998) := by
  let a := (1.08998:ℝ)
  let f := fun (x _ : ℝ) => max (x-a) 0
  let g := fun (_ y : ℝ) => max (y-a) 0
  let k := fun (x y : ℝ) => shoulder a y x
  have hh : first a = (f + g + middle a + (2:ℝ) • k - shoulder a) := by
    funext x y
    exact first_identity (by unfold a;norm_num) x y
  have hf : 0.02007 ≤ P f := (high_floor h).trans (h.mono (fun x _ =>
    max_le_max (by unfold a; linarith) le_rfl))
  have hg : P g = P f := h.swap g
  have hk : P k = P (shoulder a) := h.swap k
  change _ ≤ P (first a)
  rw [hh,map_sub,map_add,map_add,map_add,map_smul,smul_eq_mul,hg,hk]
  linarith only [hf,mid_floor h (by unfold a;norm_num : 1.08 ≤ a),
    shoulder_floor h (by unfold a;norm_num : a ≤ 1.09)]

lemma gain_floor (h : Good P) {J : ℕ} (hJ : 17 ≤ J) :
    0.07069 ≤ P (gain J) := by
  change _ ≤ P (first 1.08998 + (3:ℝ) • (fun x y => ∑ e ∈ Icc 2 J, credit e x y))
  rw [map_add,map_smul,smul_eq_mul]
  linarith only [first_floor h,higher_floor h hJ]

#print axioms gain_floor
end OAI.NumberTheory.ABC.Count.Joint
