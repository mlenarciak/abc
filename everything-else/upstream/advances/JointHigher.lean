module
public import JointClips
import all JointClips
import all JointGrid
import all JointLaw
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open Finset Real Maximum

variable {P : Law}

def bill (e : ℕ) (x : ℝ) := max (x + 1.28 - 0.19*e) 0 / e
def credit (e : ℕ) (x y : ℝ) := max (bill e x - max (1.09-y) 0) 0

lemma lower_rate : 0.826 ≤ exp (-0.19) := by
  rw [show -(0.19:ℝ)=↑(32:ℕ)*(-0.19/32) by norm_num,exp_nat_mul]
  have h := add_one_le_exp (-0.19/32)
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h _)

lemma higher_strikes (h : Good P) {m : ℕ} (hm : m ∈ Icc 1 (16:ℕ)) :
    0.00269 * (0.826^m/m) ≤ P (credit (m+1)) := by
  have hm0 : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hm).1
  have hm1 : 0 < (m:ℝ) := by linarith
  have hm2 : (m:ℝ) ≤ 16 := by exact_mod_cast (mem_Icc.mp hm).2
  let d := 1/(200*m:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 0.005 := by unfold d; rw [div_le_iff₀ (by positivity)]; linarith
  have hmd : m * d = 1/200 := by unfold d; field_simp
  let U (i : ℕ) := -1.09+0.19*m+((m:ℝ)+1)*i*d
  let V (i : ℕ) := 1.09 - ((i:ℝ)-1)*d
  let F (i : ℕ) (x y : ℝ) := hit (U i) x * hit (V i) y
  have hh := grid (n:=432) hd.le h F (credit (m+1))
    (fun _ _ _ => mixed_alt ..) (fun _ _ => le_max_right ..)
  apply le_trans _ (hh ?_)
  · have hb : ∀ i ∈ Icc 1 (432:ℕ),
        (0.0555^2 * 0.995 * 0.826^m) * exp (-(i/200:ℝ)) ≤ P (F i) := by
      intro i hi
      have hi' : (i:ℝ) ≤ 432 := by exact_mod_cast (mem_Icc.mp hi).2
      have hi0 : 1 ≤ (i:ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hi).1
      have hid : i*d ≤ 2.16 := by linarith only [mul_le_mul hi' hd' hd.le (by norm_num)]
      have h0 : -1.09 ≤ U i := by
        unfold U
        linarith only [hm0,show 0 ≤ ((m:ℝ)+1)*i*d by positivity]
      have h1 : U i ≤ 5 := by
        unfold U
        by_cases hl : (m:ℝ) ≤ 8
        · linarith only [hl,hid,hi',congrArg (fun z : ℝ => z*i) hmd]
        · have hb : d ≤ 0.000625 := by
            unfold d
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith only [hm2,hi',mul_le_mul hi' hb hd.le (by norm_num),
            congrArg (fun z : ℝ => z*i) hmd]
      have h2 : -1.09 ≤ V i := by unfold V; linarith only [hid,hd]
      have h3 : V i ≤ 5 := by unfold V; linarith only [mul_le_mul_of_nonneg_right hi0 hd.le]
      have he : exp (-(U i + V i)) = exp (-0.19)^m * exp (-(i/200:ℝ)) * exp (-d) := by
        rw [← exp_nat_mul,← exp_add,← exp_add]
        unfold U V
        congr 1
        linarith only [congrArg (fun z : ℝ => z*i) hmd]
      have hw : 0.995 ≤ exp (-d) := by linarith only [add_one_le_exp (-d),hd']
      have hv := mixed h h0 h1 h2 h3
      rw [he] at hv
      refine le_trans ?_ hv
      have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) lower_rate m) hw (by norm_num)
        (pow_nonneg (exp_pos _).le _)
      linarith only [mul_le_mul_of_nonneg_right ht (exp_pos (-(i/200:ℝ))).le]
    have ht := sum_le_sum hb
    rw [← mul_sum] at ht
    have hu := mul_le_mul_of_nonneg_left (grid_rate 432) (show (0:ℝ) ≤ 0.826^m by positivity)
    unfold d
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht hm1.le,mul_le_mul_of_nonneg_right hu hm1.le,
      mul_le_mul_of_nonneg_right e432 (show (0:ℝ) ≤ 0.826^m * m by positivity),
      show (0:ℝ) ≤ 0.826^m*m by positivity]
  · intro i hi j hj hij x y h₁ h₂
    have hu : U j ≤ x := by
      by_contra hv
      simp only [F,hit,ite_eq_right hv,zero_mul,zero_ne_one] at h₂
    have hv : V i ≤ y := by
      by_contra hw
      simp only [F,hit,ite_eq_right hw,mul_zero,zero_ne_one] at h₁
    have hi0 : 1 ≤ (i:ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hi).1
    have hx : j*d ≤ bill (m+1) x := by
      unfold bill
      rw [Nat.cast_add_one,le_div_iff₀ (by positivity)]
      unfold U at hu
      exact le_trans (by linarith only [hu]) (le_max_left ..)
    have hy : max (1.09-y) 0 ≤ (i-1:ℝ)*d :=
      max_le (by unfold V at hv;linarith only [hv]) (mul_nonneg (sub_nonneg.mpr hi0) hd.le)
    unfold credit
    exact le_trans (by linarith only [hx,hy]) (le_max_left ..)

lemma higher_floor (h : Good P) {J : ℕ} (hJ : 17 ≤ J) :
    0.00465 ≤ P (fun x y => ∑ e ∈ Icc 2 J, credit e x y) := by
  have hm : 1.73 ≤ ∑ m ∈ Icc 1 (16:ℕ), (0.826:ℝ)^m/m := by
    rw [show Icc 1 16=({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
  have hh := sum_le_sum (s:=Icc 1 (16:ℕ)) (fun _ he => higher_strikes h he)
  rw [← mul_sum, ← map_sum] at hh
  refine le_trans (by linarith only [hm]) (hh.trans (h.mono ?_))
  intro x y
  rw [Finset.sum_apply,Finset.sum_apply]
  have he : ∑ m ∈ Icc 1 (16:ℕ), credit (m+1) x y =
      ∑ e ∈ Icc 2 (17:ℕ), credit e x y := by
    refine sum_bij' (fun m _ => m+1) (fun e _ => e-1) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at *; omega
    · intro e he; simp only [mem_Icc] at *; omega
    · intros;omega
    · intro e he; simp only [mem_Icc] at *; omega
    · intros; rfl
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hJ)
    (fun _ _ _ => le_max_right ..)

#print axioms higher_floor
end OAI.NumberTheory.ABC.Count.Joint
