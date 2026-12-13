import WideCapSigned
import WideCapSearch

/-! One computable search interval works for signed powers and all optimizers. -/

namespace ABCHeight.WideCap
open Real TwoNorms.Benchmark

lemma adequate_of_search (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Adequate ((p:ℝ)/q) (searchIndex p q) := by
  have hh := clock_spec.mp (search_ok hp hq)
  refine ⟨hh.1, ?_⟩
  apply le_trans _ hh.2
  have hd : 0 < radius ((p:ℝ)/q) :=
    zero_lt_one.trans (radius_one (by positivity))
  have hl := Real.log_le_log hd
    (by linarith : radius ((p:ℝ)/q) ≤ radius ((p:ℝ)/q)+0.000001)
  change score (radius ((p:ℝ)/q)) ≤ _
  unfold score
  linarith only [hl]

theorem signed_above {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0)
    (hh : (tower (searchIndex p q):ℝ) ≤ log ((max |a| (max |b| |c|) : ℤ):ℝ)) :
    (max |a| (max |b| |c|))^q <
      UniqueFactorizationMonoid.radical (a*b*c) ^ (p+q) := by
  have hz : (0:ℤ) < max |a| (max |b| |c|) :=
    lt_of_lt_of_le (abs_pos.mpr ha) (le_max_left ..)
  have hr : (0:ℤ) ≤ UniqueFactorizationMonoid.radical (a*b*c) := by
    rw [← Int.radical_natAbs_eq_radical]
    positivity
  have hc' := signed_strict (by positivity) (adequate_of_search p q hp hq) ha hb hc cop hs hh
  have h := pow_lt_pow_left₀ hc' (by positivity) hq.ne'
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1+(p:ℝ)/q)*q = ((p+q:ℕ):ℝ) by push_cast; field_simp; ring,
    Real.rpow_natCast] at h
  exact_mod_cast h

theorem signed_search {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0)
    (hh : (searchLimit p q:ℤ) ≤ max |a| (max |b| |c|)) :
    (max |a| (max |b| |c|))^q <
      UniqueFactorizationMonoid.radical (a*b*c) ^ (p+q) := by
  apply signed_above hp hq ha hb hc cop hs
  have hx : (3:ℝ)^tower (searchIndex p q) ≤ ((max |a| (max |b| |c|) : ℤ):ℝ) := by
    unfold searchLimit at hh
    exact_mod_cast hh
  refine le_trans ?_ (Real.log_le_log (by positivity) hx)
  rw [Real.log_pow]
  exact le_mul_of_one_le_right (by positivity) (by linarith [Real.log_three_gt_d9])

#print axioms signed_above
#print axioms signed_search

end ABCHeight.WideCap
