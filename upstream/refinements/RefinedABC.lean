import WideSigned
import SignedSpecialize
import NumericalTowers
import QuarticMass

/-! Explicit bounds after the signed line estimate, the wider degree
allowance, the valuation-one correction, and the shorter digit schedule. -/
namespace ABCHeight.Refined
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Powers

private theorem epsilon {t : ℝ} (ht : 23 ≤ t) :
    0 < 1/clock t ∧ 1/clock t ≤ 1/8 ∧ 1 ≤ 1/clock t*(log (master t) + 321/125) := by
  have ht0 := clock_pos ht
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by unfold clock; linarith), ?_⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ht0, one_mul]
  exact add_le_add (master_log t) le_rfl

theorem at_length {t : ℝ} (ht : 23 ≤ t) :
    Grant (Digits.cost (master t)) (1/clock t) (43/(master t:ℝ)) := by
  intro u h
  obtain ⟨P,hP,hs⟩ := Digits.realize (master_ge t) h
  obtain ⟨he,h8,hb⟩ := epsilon ht
  rw [← hs] at hb
  have H := Sharp.weighted_radical Sharp.signedLine P u hP he h8 hb
  rw [hs] at H
  refine lt_of_le_of_lt ?_ H
  change _ ≤ (1 - (1591/500 * (1/clock t) + 2 / (master t:ℝ) + 40 / (master t:ℝ))) * u.H -
      11/125 * (1/clock t) * log u.a + 109/100 * (1/clock t) * mass u
  have hp := master_pos t
  have hu := u.H_pos
  have hu0 : 0 ≤ u.H/(master t:ℝ) := by positivity
  linear_combination hu0

theorem main {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 327/100 - 641/250*η ≤ η*t)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.cost (master t) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) := by
  obtain ⟨u, rfl, ab⟩ := Rational.reorder ha hb hadd cop
  rw [← ab]
  change (1-η)*u.H < u.R
  have ht0 := clock_pos ht
  have hu := u.H_pos
  have h1 : log u.a ≤ u.H := Probes.entry_le u 0
  have h2 : 0 ≤ mass u := Finset.sum_nonneg fun _ _ => le_max_left _ _
  apply lt_of_le_of_lt _ (at_length ht u hH)
  linear_combination u.H * general_budget ht hη h + (11/125*(1/clock t)) * h1 +
    (109/100*(1/clock t)) * h2

theorem smooth {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 523/250 - 48/125*η ≤ η*t)
    {b c : ℕ} (hb : 0 < b) (hadd : 1+b=c) (hr : log (radical b) ≤ 100)
    (hH : Digits.cost (master t) ≤ log c) :
    (1-η)*log c < log (radical (1*b*c)) := by
  let u : Triple := ⟨1,b,c,by decide,hb,hadd,Nat.coprime_one_left b⟩
  obtain ⟨P,hP,hs⟩ := Digits.realize (master_ge t) hH
  obtain ⟨he,h8,hb'⟩ := epsilon ht
  rw [← hs] at hb'
  apply Sharp.smooth_radical Sharp.signedLine P u hP rfl hr he h8 hb'
  rw [hs]
  have H := budget ht (by norm_num : (2:ℝ) ≤ 523/250) hη h
  convert H using 1
  ring

theorem weighted {t δ : ℝ} (ht : 23 ≤ t) (hδ : 0 < δ) (h : 109/5 - 48/125*δ ≤ δ*t)
    {r s : ℕ} (hrs : WeightedABC.Allowed r s)
    (hex : WeightedABC.W r s ≤ (r:ℝ)^(4-δ)) :
    8 * log r < Digits.cost (master t) :=
  quartic (at_length ht) (epsilon ht).1 (epsilon ht).2.1 hrs (quartic_budget ht hδ h) hex

theorem quartic_594 {r s : ℕ} (hrs : WeightedABC.Allowed r s)
    (hex : WeightedABC.W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8 * log r < (tower 594:ℝ) :=
  (weighted (by norm_num : (23:ℝ) ≤ 6969/20) (by norm_num) (by norm_num) hrs hex).trans_le
    Digits.cost_quartic

private theorem smooth_entry (b : ℕ) : log (radical (A b)) ≤ 100 := by
  have he : radical (A b) = UniqueFactorizationMonoid.radical (A b) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  have ha : UniqueFactorizationMonoid.radical (A b) ≤ 377 := by
    unfold A
    rw [UniqueFactorizationMonoid.radical_pow _ (by decide : 2 ≠ 0)]
    simpa only [mul_one] using TwoNorms.Benchmark.radical_le b
  rw [he]
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
    (show ((UniqueFactorizationMonoid.radical (A b) : ℕ) : ℝ) ≤ 2^9 by
      exact_mod_cast ha.trans (by decide : 377 ≤ 2^9))
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith [Real.log_two_lt_d9]

theorem mordell {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 523/250 - 48/125*η ≤ η*t)
    {b : ℕ} (hH : Digits.cost (master t) ≤ log (F b)) :
    (1-η)*log (F b) < log (R b) := by
  have add : 1 + A b = F b := by rw [add_comm, triple_sum]
  have H := smooth ht hη h (A_pos b) add (smooth_entry b) hH
  unfold R
  rw [Nat.radical_eq_prod_primeFactors, Nat.mul_comm (A b) 1]
  exact H

theorem mordell_40 {b : ℕ} (hH : (tower 40:ℝ) ≤ log (F b)) :
    (10/11)*log (F b) < log (R b) := by
  rw [show (10:ℝ)/11 = 1 - 1/11 by norm_num]
  apply mordell (by norm_num : (23:ℝ) ≤ 921/40) (by norm_num) (by norm_num)
  rw [master_floor]
  exact Digits.floor_cost.trans hH

theorem mordell_57 {b : ℕ} (hH : (tower 57:ℝ) ≤ log (F b)) :
    (15/16)*log (F b) < log (R b) := by
  rw [show (15:ℝ)/16 = 1 - 1/16 by norm_num]
  exact mordell (by norm_num : (23:ℝ) ≤ 331/10) (by norm_num) (by norm_num)
    (Digits.cost_331.trans hH)

theorem benchmark {b h : ℕ} (hh : Hits b h) :
    6*b < tower 40 := by
  refine hit_index_bound hh (tower_large (by decide)) ?_
  intro hH
  linarith [mordell_40 hH, height_lower b,show (0:ℝ) ≤ b by positivity]

#print axioms at_length
#print axioms main
#print axioms smooth
#print axioms weighted
#print axioms quartic_594
#print axioms mordell_40
#print axioms mordell_57
#print axioms benchmark
end ABCHeight.Refined
