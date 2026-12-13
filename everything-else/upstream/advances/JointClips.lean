module
public import JointGrid
import all JointGrid
import all JointLaw
import all MaximumRates
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open Finset Real Maximum

variable {P : Law}

def shoulder (a x y : ℝ) := min (max (x-a) 0) (max (-y-a) 0)
def middle (a x y : ℝ) := max (min x a + min y a) 0

lemma e1600 : exp (-(↑(1600:ℕ)/200)) ≤ 0.001 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _),
    show (↑(1600:ℕ)/200:ℝ)=↑(8:ℕ)*1 by norm_num,exp_nat_mul]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283)
    exp_one_gt_d9.le 8]

lemma e320 : exp (-(↑(320:ℕ)/200)) ≤ 0.203 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hh := exp_floor (1.6/32) (by norm_num) 32
  rw [show (↑(32:ℕ):ℝ)*(1.6/32)=↑(320:ℕ)/200 by norm_num] at hh
  linarith only [hh]

lemma e432 : exp (-(↑(432:ℕ)/200)) ≤ 0.116 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hh := exp_floor (2.16/32) (by norm_num) 32
  rw [show (↑(32:ℕ):ℝ)*(2.16/32)=↑(432:ℕ)/200 by norm_num] at hh
  linarith only [hh]

lemma high_floor (h : Good P) :
    0.02007 ≤ P (fun x _ => max (x-1.09) 0) := by
  let F (i : ℕ) (x _ : ℝ) := hit (1.09 + i/200) x
  have hh := grid (n:=1600) (d:=1/200) (by norm_num) h F (fun x _ => max (x-1.09) 0)
    (fun _ _ _ => hit_alt ..) (fun _ _ => le_max_right ..)
  apply le_trans _ (hh ?_)
  · have hb := sum_le_sum (s:=Icc 1 (1600 : ℕ)) (fun i hi =>
      h.high (i/200) (by positivity) (by
        linarith only [show (i:ℝ) ≤ 1600 by exact_mod_cast (mem_Icc.mp hi).2]))
    rw [← mul_sum] at hb
    unfold F
    linarith only [hb,grid_rate 1600,e1600]
  · intro i hi j _ _ x y _ hj
    have hu : 1.09+j/200 ≤ x := by
      by_contra hv
      simp [F,hit,hv] at hj
    linarith only [hu, le_max_left (x-1.09) (0:ℝ), show 1 ≤ (i:ℝ) from Nat.one_le_cast.mpr (mem_Icc.mp hi).1]

lemma mid_floor (h : Good P) {a : ℝ} (ha : 1.08 ≤ a) : 0.0066 ≤ P (middle a) := by
  let F (i : ℕ) (x y : ℝ) := hit (-1.08 + i/200) x * hit (1.085 - i/200) y
  have hh := grid (n:=432) (d:=1/200) (by norm_num) h F (middle a)
    (fun _ _ _ => mixed_alt ..) (fun _ _ => le_max_right ..)
  apply le_trans _ (hh ?_)
  · have hb : ∀ i ∈ Icc 1 (432:ℕ), 0.0555^2 * 0.995 ≤ P (F i) := by
      intro i hi
      have hi' : (i:ℝ) ≤ 432 := by exact_mod_cast (mem_Icc.mp hi).2
      have hi0 : 1 ≤ (i:ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hi).1
      have hv := mixed h (u:=-1.08 + i/200) (v:=1.085 - i/200)
        (by linarith) (by linarith) (by linarith) (by linarith)
      refine le_trans ?_ hv
      exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-(-1.08 + (i:ℝ)/200 + (1.085 - i/200)))]) (by positivity)
    have ht := sum_le_sum hb
    rw [sum_const,Nat.card_Icc,nsmul_eq_mul] at ht
    norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] at ht
    linarith only [ht]
  · intro i hi j hj _ x y h₁ h₂
    have hu : -1.08+j/200 ≤ x := by
      by_contra hv
      simp only [F,hit,ite_eq_right hv,zero_mul,zero_ne_one] at h₂
    have hv : 1.085-i/200 ≤ y := by
      by_contra hw
      simp only [F,hit,ite_eq_right hw,mul_zero,zero_ne_one] at h₁
    have hi0 : 1 ≤ (i:ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hi).1
    have hj' : (j:ℝ) ≤ 432 := by exact_mod_cast (mem_Icc.mp hj).2
    have hx : -1.08+j/200 ≤ min x a := le_min hu (by linarith)
    have hy : 1.085-i/200 ≤ min y a := le_min hv (by linarith)
    unfold middle
    exact le_trans (by linarith only [hx,hy]) (le_max_left ..)

lemma shoulder_floor (h : Good P) {a : ℝ} (ha : a ≤ 1.09) :
    0.010 ≤ P (shoulder a) := by
  let F (i : ℕ) (x y : ℝ) := hit (1.09 + i/200) x * miss (-1.09 - i/200) y
  have hh := grid (n:=320) (d:=1/200) (by norm_num) h F (shoulder a)
    (fun i x _ => by unfold F; rcases hit_alt (1.09+i/200) x with b|b <;> simp [b,miss_alt])
    (fun _ _ => le_min (le_max_right ..) (le_max_right ..))
  apply le_trans _ (hh ?_)
  · have hb : ∀ i ∈ Icc 1 (320:ℕ), 0.0202 * (exp (-(i/200:ℝ)) - 0.184) ≤ P (F i) := by
      intro i hi
      have hi' : (i:ℝ) ≤ 320 := by exact_mod_cast (mem_Icc.mp hi).2
      have hv := h.high (i/200) (by positivity) (by linarith)
      have hw := h.upper (i/200) (by positivity) (by linarith)
      have hp : 0 ≤ P (fun x _ => miss (-1.09-i/200) x) := by
        rw [← h.const 0]
        apply h.mono
        intro x _
        rcases miss_alt (-1.09-i/200) x with h'|h' <;> simp [h']
      unfold F
      rw [h.indep]
      have ht := mul_le_mul hw hv (by positivity) hp
      linarith only [ht, show exp (-(i/200:ℝ))*exp (i/200) = 1 by rw [← exp_add,neg_add_cancel,exp_zero]]
    have ht := sum_le_sum hb
    rw [← mul_sum,sum_sub_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul] at ht
    norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] at ht
    linarith only [ht,grid_rate 320,e320]
  · intro i hi j _ _ x y _ hj
    have hu : 1.09+j/200 ≤ x := by
      by_contra hv
      simp [F,hit,hv] at hj
    have hv : y < -1.09-j/200 := by
      by_contra! hw
      simp only [F,miss,hit,ite_eq_left hw,sub_self,mul_zero,zero_ne_one] at hj
    have hi0 : 1 ≤ (i:ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hi).1
    unfold shoulder
    exact le_min (le_trans (by linarith) (le_max_left ..))
      (le_trans (by linarith) (le_max_left ..))

#print axioms high_floor
#print axioms mid_floor
#print axioms shoulder_floor
end OAI.NumberTheory.ABC.Count.Joint
