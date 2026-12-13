import ShiftQuartic

/-! Pointwise fourth-logarithm estimates for primitive sums
and for the whole quartic family. -/
namespace ABCHeight.Shift

open OAI.NumberTheory.ABC Real TwoNorms.Benchmark

noncomputable def L (H : ℝ) : ℝ := log (log (log H))

private theorem scale3 {s : ℕ} (hs : (10:ℝ)^10 ≤ s) :
    L (Digits.cost s) ≤ 54 * log s + 74.09 := by
  obtain ⟨_,hl,hu⟩ := cost_range hs
  have hp : (0:ℝ) < s := by linarith
  have h₀ : 0 < log (log (Digits.cost s)) := lt_of_lt_of_le (by positivity) hl
  have ht : (145:ℝ)*10^30 ≤ 3/2*10^32 := by norm_num
  apply (Real.log_le_log h₀ (hu.trans (mul_le_mul_of_nonneg_right ht (by positivity)))).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [log_ten_bounds.2,Real.log_three_lt_d9,Real.log_two_gt_d9]

theorem from_length {t H : ℝ} (ht : 23 ≤ t) (h0 : exp 1 < H)
    (hH : 1318 ≤ L H) (h : 54*t + 74.1 ≤ L H) :
    Digits.cost (master t) ≤ H := by
  have h' : 54 * max (23026/1000) t + 74.1 ≤ L H := by
    rcases max_choice ((23026:ℝ)/1000) t with he|he <;> rw [he] <;> linarith
  have hl : L (Digits.cost (master t)) ≤ L H :=
    (scale3 (master_ge t)).trans (by linarith only [h',master_upper ht])
  have hu := (exp_pos 1).trans h0
  have hm := master_ge t
  have he : exp 1 < Digits.cost (master t) := by
    apply lt_of_lt_of_le _ (Digits.cost_lower hm)
    rw [exp_lt_exp,one_lt_exp_iff]
    have := master_pos t
    positivity
  have ht' := (exp_pos 1).trans he
  have hh := (Real.lt_log_iff_exp_lt ht').mpr he
  have hk := (Real.lt_log_iff_exp_lt hu).mpr h0
  unfold L at hl
  rw [Real.log_le_log_iff (log_pos hh) (log_pos hk),
      Real.log_le_log_iff (by linarith) (by linarith),
      Real.log_le_log_iff ht' hu] at hl
  exact hl

theorem integer_defect {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (h0 : exp 1 < log c) (h : 1318 ≤ L (log c)) :
    (log c - log (radical (a*b*c))) * (L (log c) + 19.8) < 144 * log c := by
  let t := (L (log c) - 74.1)/54
  have ht : 23 ≤ t := by unfold t; linarith
  have hh := from_length ht h0 h (by unfold t; linarith)
  let x := L (log c) + 19.8
  have hx : 0 < x := by unfold x; linarith
  let η := (144)/x
  have hη : 0 < η := by unfold η; positivity
  have hm : η*x = 144 := div_mul_cancel₀ _ hx.ne'
  have he : 8/3 ≤ η*(t+1.7396) := by
    unfold x at hm
    unfold t
    linarith only [hm,hη]
  have hi := mul_lt_mul_of_pos_right (main ht hη he ha hb hadd cop hh) hx
  have hj : η*x*log c = 144*log c := by rw [hm]
  change _ * x < _
  linarith only [hi,hj]

theorem quartic_defect {r s : ℕ} (hs : 0 < s) (hr : s < r) (cop : r.Coprime s)
    (h0 : exp 1 < 8 * log r) (h : 1318 ≤ L (8 * log r)) :
    (4*log r - log (WeightedABC.W r s)) * (L (8 * log r) + 19.8) < 1152 * log r := by
  let t := (L (8 * log r) - 74.1)/54
  have ht : 23 ≤ t := by unfold t; linarith
  have hh := from_length ht h0 h (by unfold t; linarith)
  let x := L (8 * log r) + 19.8
  have hx : 0 < x := by unfold x; linarith
  let δ := (1152)/x
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : δ*x = 1152 := div_mul_cancel₀ _ hx.ne'
  have he : 64/3 ≤ δ*(t+1.7395) := by
    unfold x at hm
    unfold t
    linarith only [hm,hδ]
  have hw : (r:ℝ)^(4-δ) < WeightedABC.W r s :=
    lt_of_not_ge (fun hex => (quartic_all ht hδ he hs hr cop hex).not_ge hh)
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans hr)
  have hi := mul_lt_mul_of_pos_right (Real.log_lt_log (by positivity) hw) hx
  rw [Real.log_rpow hr] at hi
  have hj : δ*x*log r = 1152*log r := by rw [hm]
  change _ * x < _
  linarith only [hi,hj]

#print axioms quartic_defect

#print axioms integer_defect
end ABCHeight.Shift
