import ShiftABC
import OAI.NumberTheory.ABC.Rational.Deduction

/-! Exact height optimization for the sufficient conditions in
ABCHeight.Shift.general_unconditional. These are bounds on this proof method. -/

namespace ABCHeight.Shift

open OAI.NumberTheory.ABC.DigitTransport Real ABCHeight.Digits TwoNorms.Benchmark

/-- Feasibility at the stated height using the two numerical hypotheses on ε. -/
def Feasible (η H : ℝ) : Prop :=
  ∃ (P : Params) (ε : ℝ), P.H = H ∧ 0 < ε ∧ ε ≤ 1/8 ∧
    1 ≤ ε * (log P.s + 3073/1000) ∧
    (8/3 + 4/3*η)*ε + 2/P.s + 56/(P.s:ℝ) ≤ η

/-- At fixed s both charges are smallest at the least admissible ε. -/
def Eligible (η : ℝ) (s : ℕ) : Prop :=
  (10:ℝ)^10 ≤ s ∧
    (8/3 + 4/3*η)*(1/clock (log s)) + 2/s + 56/(s:ℝ) ≤ η

theorem cost_mono : Monotone cost := by
  intro s t h
  have hd : Digits.digits s ≤ Digits.digits t := by unfold Digits.digits Digits.exponent; gcongr
  have hw : width s (Digits.digits s) ≤ width t (Digits.digits t) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.clog_mono_right
    unfold axisCount
    gcongr
  unfold cost gap tests
  rw [one_div, div_inv_eq_mul, one_div, div_inv_eq_mul]
  gcongr

private lemma log_floor {s : ℕ} (hs : (10:ℝ)^10 ≤ s) : 23 ≤ log s := by
  have h := log_le_log (by positivity) hs
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith only [h, log_ten_bounds.1]

theorem eligible_of_master {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 8/3 ≤ η*(t+1.7396)) :
    Eligible η (master t) := by
  refine ⟨master_ge t, le_trans ?_ (budget ht hη h)⟩
  have hδ : 1/clock (log (master t)) ≤ 1/clock t :=
    one_div_le_one_div_of_le (clock_pos ht) (add_le_add (master_log t) le_rfl)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hδ (by positivity)) le_rfl) le_rfl

theorem eligible_exists {η : ℝ} (hη : 0 < η) : ∃ s, Eligible η s := by
  let t := 23 + 8/3/η
  have ht : 23 ≤ t := le_add_of_nonneg_right (by positivity)
  refine ⟨master t, eligible_of_master ht hη ?_⟩
  unfold t
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  linarith only [hη]

private theorem feasible_iff_exists {η H : ℝ} (hη : 0 < η) :
    Feasible η H ↔ ∃ s, Eligible η s ∧ cost s ≤ H := by
  constructor
  · rintro ⟨P, ε, hP, _, _, hE, h⟩
    refine ⟨P.s, ⟨P.s_lo, le_trans ?_ h⟩, (Digits.feasible_iff P.s_lo).mp ⟨P, hP, rfl⟩⟩
    have hu : 1/clock (log P.s) ≤ ε :=
      (div_le_iff₀ (clock_pos (log_floor P.s_lo))).mpr hE
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl) le_rfl
  · rintro ⟨s, ⟨hs, h⟩, hc⟩
    obtain ⟨P, hP, rfl⟩ := realize hs hc
    have hl := log_floor hs
    have ht := clock_pos hl
    exact ⟨P, 1/clock (log P.s), hP, by positivity,
      one_div_le_one_div_of_le (by norm_num) (by unfold clock; linarith),
      (div_mul_cancel₀ _ ht.ne').ge, h⟩

noncomputable def least {η : ℝ} (hη : 0 < η) : ℕ := by
  classical
  exact Nat.find (eligible_exists hη)

/-- The exact least allowed height at every positive deficit. -/
theorem feasible_iff {η H : ℝ} (hη : 0 < η) :
    Feasible η H ↔ cost (least hη) ≤ H := by
  classical
  rw [feasible_iff_exists hη]
  constructor
  · rintro ⟨s,hs,h⟩
    exact (cost_mono (Nat.find_min' (eligible_exists hη) hs)).trans h
  · exact fun h => ⟨least hη, Nat.find_spec (eligible_exists hη), h⟩

/-- The radical estimate at that exact sufficient height. -/
theorem optimized {η : ℝ} (hη : 0 < η) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hadd : a+b=c) (cop : a.Coprime b) (hH : cost (least hη) ≤ log c) :
    (1-η)*log c < log (OAI.NumberTheory.ABC.radical (a*b*c)) := by
  obtain ⟨P, ε, hP, he, he', hi, hbgt⟩ := (feasible_iff hη).mpr hH
  obtain ⟨u, rfl, ab⟩ := OAI.NumberTheory.ABC.Rational.reorder ha hb hadd cop
  rw [← ab]
  exact general_unconditional P u hP he he' hi hbgt

theorem feasible_master {t η H : ℝ} (ht : 23 ≤ t) (hη : 0 < η)
    (h : 8/3 ≤ η*(t+1.7396)) (hH : cost (master t) ≤ H) : Feasible η H :=
  (feasible_iff_exists hη).mpr ⟨_, eligible_of_master ht hη h, hH⟩

private lemma log_lower {η : ℝ} {s : ℕ} (hs : Eligible η s) :
    8/3 + (4/3 - 3073/1000)*η < η*log s := by
  have hc := clock_pos (log_floor hs.1)
  have hp : (0:ℝ) < s := by linarith only [hs.1]
  have h : (8/3 + 4/3*η)*(1/clock (log s)) < η := by
    linarith only [hs.2, show 0 < 2/(s:ℝ) by positivity, show 0 < 56/(s:ℝ) by positivity]
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ hc] at h
  unfold clock at h
  linarith only [h]

private lemma monotone_tower : Monotone fun m => (tower m : ℝ) := by
  intro m n h
  change (tower m:ℝ) ≤ tower n
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) h) 50)) 3))

private lemma tower_iff {η : ℝ} (hη : 0 < η) {m : ℕ} (yes : Feasible η (tower (m+1)))
    (no : ¬Feasible η (tower m)) (n : ℕ) :
    Feasible η (tower n) ↔ m+1 ≤ n := by
  rw [feasible_iff hη] at yes no ⊢
  constructor
  · intro hn
    by_contra! h
    exact no (hn.trans (monotone_tower (show n ≤ m by omega)))
  · intro h
    exact yes.trans (monotone_tower h)

theorem eighth_optimal (n : ℕ) : Feasible (1/8) (tower n) ↔ 38 ≤ n := by
  apply tower_iff (m := 37) (by norm_num)
    (feasible_master (by norm_num) (by norm_num) (by norm_num) floor_cost)
  rw [feasible_iff_exists (by norm_num)]
  rintro ⟨s,hs,h⟩
  exact (floor_lower hs.1).not_ge h

theorem sixteenth_optimal (n : ℕ) : Feasible (1/16) (tower n) ↔ 66 ≤ n := by
  apply tower_iff (m := 65) (by norm_num)
    (feasible_master (by norm_num) (by norm_num) (by norm_num) cost_66)
  rw [feasible_iff_exists (by norm_num)]
  rintro ⟨s,hs,h⟩
  apply (below hs.1 (by decide : 1 ≤ 65) ?_).not_ge h
  push_cast
  linarith only [log_lower hs, Real.log_two_lt_d9]

theorem cost_266 : cost (master 168.93) ≤ (tower 266 : ℝ) := by
  apply master_fits (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem sixtyfourth_optimal (n : ℕ) : Feasible (1/64) (tower n) ↔ 266 ≤ n := by
  apply tower_iff (m := 265) (by norm_num)
    (feasible_master (by norm_num) (by norm_num) (by norm_num) cost_266)
  rw [feasible_iff_exists (by norm_num)]
  rintro ⟨s,hs,h⟩
  apply (below hs.1 (by decide : 1 ≤ 265) ?_).not_ge h
  push_cast
  linarith only [log_lower hs, Real.log_two_lt_d9]

theorem quartic_optimal (n : ℕ) : Feasible (1/128) (tower n) ↔ 532 ≤ n := by
  apply tower_iff (m := 531) (by norm_num)
    (feasible_master (by norm_num) (by norm_num) (by norm_num) cost_532)
  rw [feasible_iff_exists (by norm_num)]
  rintro ⟨s,hs,h⟩
  apply (below hs.1 (by decide : 1 ≤ 531) ?_).not_ge h
  push_cast
  linarith only [log_lower hs, Real.log_two_lt_d9]

#print axioms feasible_iff
#print axioms optimized
#print axioms eighth_optimal
#print axioms sixteenth_optimal
#print axioms sixtyfourth_optimal
#print axioms quartic_optimal

end ABCHeight.Shift
