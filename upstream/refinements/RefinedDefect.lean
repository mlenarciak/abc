import RefinedABC
import LogHeightDefect

/-! A pointwise fourth-logarithm form of the improved bounds.
In this file H is log c, so L H is the fourth iterated logarithm of c. -/
namespace ABCHeight.Refined
open OAI.NumberTheory.ABC Real Powers TwoNorms.Benchmark

private theorem scale3 {s : ℕ} (hs : (10:ℝ)^10 ≤ s) :
    L (Digits.cost s) ≤ 59 * log s + 2073/100 := by
  have h0 : 0 < (s:ℝ) := by linarith
  have h1 : 1 ≤ (s:ℝ) := by linarith
  have h7 : 0 < (Digits.digits s:ℝ) := Digits.digits_pos s
  have hc : log 1000 ≤ 10 := by
    rw [show (1000:ℝ)=10^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith [log_ten_bounds.2]
  have hpos : 0 < log 1000 + 7 * log (Digits.digits s) := by
    have hu : 0 ≤ Digits.exponent s := by unfold Digits.exponent; positivity
    linarith only [hu,(Digits.digits_range s).1,Real.log_pos (by norm_num : (1:ℝ)<1000)]
  have he : log 1000 + 7*log (Digits.digits s) ≤ 10^9*(s:ℝ)^59 := by
    have hl := (Digits.digits_range s).2
    unfold Digits.exponent at hl
    have ha := mul_le_mul_of_nonneg_left hs (show 0 ≤ (s:ℝ)^58 by positivity)
    rw [← pow_succ, show 58+1=59 from rfl] at ha
    linarith only [ha,hc,hl,one_le_pow₀ (n := 58) h1]
  rw [L, Digits.cost, log_exp, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  apply (Real.log_le_log hpos he).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [log_ten_bounds.2]

private theorem large_cost (s : ℕ) : exp 1 < Digits.cost s := by
  have hk : (1:ℝ) ≤ Digits.digits s := by
    unfold Digits.digits
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  rw [Digits.cost, exp_lt_exp]
  linarith only [one_le_pow₀ (n := 7) hk]

theorem from_length {t H : ℝ} (ht : 23 ≤ t) (h0 : exp 1 < H)
    (hH : 1380 ≤ L H) (h : 59*t + 2074/100 ≤ L H) :
    Digits.cost (master t) ≤ H := by
  have h' : 59 * max (23026/1000) t + 2074/100 ≤ L H := by
    rcases max_choice ((23026:ℝ)/1000) t with he|he <;> rw [he] <;> linarith
  have hl : L (Digits.cost (master t)) ≤ L H :=
    (scale3 (master_ge t)).trans (by linarith only [h',Digits.master_upper ht])
  have hu := (exp_pos 1).trans h0
  have ht' := (exp_pos 1).trans (large_cost (master t))
  have hh := (Real.lt_log_iff_exp_lt ht').mpr (large_cost _)
  have hk := (Real.lt_log_iff_exp_lt hu).mpr h0
  unfold L at hl
  rw [Real.log_le_log_iff (log_pos hh) (log_pos hk),
      Real.log_le_log_iff (by linarith) (by linarith),
      Real.log_le_log_iff ht' hu] at hl
  exact hl

theorem integer_defect {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (h0 : exp 1 < log c) (h : 1380 ≤ L (log c)) :
    (log c - log (radical (a*b*c))) * (L (log c) + 130) < 19293/100 * log c := by
  let t := (L (log c) - 2074/100)/59
  have ht : 23 ≤ t := by unfold t; linarith
  have hh := from_length ht h0 h (by unfold t; linarith)
  let x := L (log c) + 130
  have hx : 0 < x := by unfold x; linarith
  let η := (19293/100)/x
  have hη : 0 < η := by unfold η; positivity
  have hm : η*x = 19293/100 := div_mul_cancel₀ _ hx.ne'
  have he : 327/100 - 641/250*η ≤ η*t := by
    unfold x at hm
    unfold t
    linarith only [hm,hη]
  have hi := mul_lt_mul_of_pos_right (main ht hη he ha hb hadd cop hh) hx
  have hj : η*x*log c = 19293/100*log c := by rw [hm]
  change _ * x < _
  linarith only [hi,hj]

theorem smooth_defect {b c : ℕ} (hb : 0 < b) (hadd : 1+b=c) (hr : log (radical b) ≤ 100)
    (h0 : exp 1 < log c) (h : 1380 ≤ L (log c)) :
    (log c - log (radical (b*c))) * (L (log c) + 19/10) < 30857/250 * log c := by
  let t := (L (log c) - 2074/100)/59
  have ht : 23 ≤ t := by unfold t; linarith
  have hh := from_length ht h0 h (by unfold t; linarith)
  let x := L (log c) + 19/10
  have hx : 0 < x := by unfold x; linarith
  let η := (30857/250)/x
  have hη : 0 < η := by unfold η; positivity
  have hm : η*x = 30857/250 := div_mul_cancel₀ _ hx.ne'
  have he : 523/250 - 48/125*η ≤ η*t := by
    unfold x at hm
    unfold t
    linarith only [hm,hη]
  have hi := mul_lt_mul_of_pos_right (smooth ht hη he hb hadd hr hh) hx
  rw [one_mul] at hi
  have hj : η*x*log c = 30857/250*log c := by rw [hm]
  change _ * x < _
  linarith only [hi,hj]


theorem quartic_defect {r s : ℕ} (hrs : WeightedABC.Allowed r s)
    (h0 : exp 1 < 8 * log r) (h : 1380 ≤ L (8 * log r)) :
    (4*log r - log (WeightedABC.W r s)) * (L (8 * log r) + 19/10) < 6431/5 * log r := by
  let t := (L (8 * log r) - 2074/100)/59
  have ht : 23 ≤ t := by unfold t; linarith
  have hh := from_length ht h0 h (by unfold t; linarith)
  let x := L (8 * log r) + 19/10
  have hx : 0 < x := by unfold x; linarith
  let δ := (6431/5)/x
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : δ*x = 6431/5 := div_mul_cancel₀ _ hx.ne'
  have he : 109/5 - 48/125*δ ≤ δ*t := by
    unfold x at hm
    unfold t
    linarith only [hm,hδ]
  have hw : (r:ℝ)^(4-δ) < WeightedABC.W r s :=
    lt_of_not_ge (fun hex => (weighted ht hδ he hrs hex).not_ge hh)
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (hrs.1.trans hrs.2.1)
  have hi := mul_lt_mul_of_pos_right (Real.log_lt_log (by positivity) hw) hx
  rw [Real.log_rpow hr] at hi
  have hj : δ*x*log r = 6431/5*log r := by rw [hm]
  change _ * x < _
  linarith only [hi,hj]

#print axioms quartic_defect

#print axioms integer_defect
#print axioms smooth_defect
end ABCHeight.Refined
