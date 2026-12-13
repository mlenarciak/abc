import OAI.NumberTheory.ABC.Effective.Statement
import WideCapSlope
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/- Adapted from JointMultiplier and JointSearch, using OpenAI's openai/math
   0a7d702 (Apache-2.0) for the comparison, lists and integer decoding. -/
namespace ABCHeight.WideCap
open Real TwoNorms.Benchmark OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

variable {δ : ℝ} {t : RawTriple} {p q : ℕ}

noncomputable def oldIndex (η : ℝ) : ℕ := ⌈64000 / η⌉₊

theorem upstream_id (η : ℝ) :
    tower (oldIndex η) = Effective.heightThreshold η := rfl

noncomputable def discount (δ : ℝ) : ℝ := δ / (1 + 1.000001 * δ)

lemma tower_scale {m : ℕ} (hm : 1 ≤ m) : 1000000 * (m+1) ≤ tower m := by
  have h : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hl := Nat.pow_le_pow_left h 49
  have hu : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have ha : 1000000*(m+1) ≤ (2^m)^50 := by
    rw [show (50:ℕ)=49+1 by decide,pow_succ]
    exact Nat.mul_le_mul (le_trans (by decide : 1000000 ≤ 2^49) hl) hu
  exact ((ha.trans Nat.lt_two_pow_self.le).trans (Nat.le_self_pow
    (by decide : (3:ℕ) ≠ 0) _)).trans Nat.lt_two_pow_self.le

lemma power_defect (hδ : 0 < δ) (H : ℝ) :
    H-(1+δ)*((1-discount δ)*H) = -δ * (H * discount δ / 1000000) := by
  unfold discount
  field_simp
  ring

lemma mem_finite_list {n : ℕ} :
    t ∈ candidates n ↔ Admissible t ∧ t.2.2 < n := by
  simp only [candidates,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
    decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hab := h.1.2.2.1
  exact ⟨t.1,by omega,t.2.1,by omega,by rw [hab]⟩

lemma old_greatest (δ : ℝ) : IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  have hf : (cut δ).Finite :=
    (candidates (cutoff δ)).finite_toSet.subset (fun _ => mem_finite_list.mpr)
  have h₂ : 2 < cutoff δ := Nat.le_pow (show 0 < heightThreshold (eta δ) from pow_pos (by decide) _)
  have hne : (cut δ).Nonempty := ⟨(1,1,2),by decide,h₂⟩
  have hh := hf.image (ratio δ)
  exact ⟨(hne.image _).csSup_mem hh,fun _ => le_csSup hh.bddAbove⟩

private lemma den_pos (p q : ℕ) (t : RawTriple) : 0 < (powerCode p q t).2 :=
  pow_pos (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos) _

lemma pow_ratio (p : ℕ) (hq : 0 < q) (t : RawTriple) :
    ratio ((p : ℝ) / q) t ^ q =
      ((powerCode p q t).1 : ℝ) / (powerCode p q t).2 := by
  have h : (1 + (p : ℝ) / q) * q = ((p + q : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  simp only [ratio, powerCode, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    h, Real.rpow_natCast, Nat.cast_pow]

private lemma ratio_nonneg (δ : ℝ) (t : RawTriple) : 0 ≤ ratio δ t :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exact comparison using q-th powers (in particular, ties are detectable). -/
theorem compareLE_iff (p : ℕ) (hq : 0 < q) (t u : RawTriple) :
    compareLE p q t u = true ↔ ratio ((p : ℝ) / q) t ≤ ratio ((p : ℝ) / q) u := by
  have hden (v : RawTriple) : 0 < ((powerCode p q v).2 : ℝ) :=
    Nat.cast_pos.mpr (den_pos p q v)
  rw [← pow_le_pow_iff_left₀ (ratio_nonneg _ _) (ratio_nonneg _ _) hq.ne',
    pow_ratio _ hq, pow_ratio _ hq, div_le_div_iff₀ (hden _) (hden _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact decide_eq_true_iff

/-- Dyadic decoding by an integer nth root of a floor. -/
theorem dyadic_eq (hq : 0 < q) (v : ℕ × ℕ) (hv : 0 < v.2)
    {x : ℝ} (hx : 0 ≤ x) (e : x ^ q = (v.1 : ℝ) / v.2) (n : ℕ) :
    dyadic q v n = ⌊x * 2 ^ n⌋₊ := by
  refine eq_of_forall_le_iff fun k => ?_
  have h : 0 ≤ x * 2 ^ n := by positivity
  rw [dyadic, Nat.le_nthRoot_iff hq.ne', Nat.le_div_iff_mul_le hv, Nat.le_floor_iff h,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h hq.ne', mul_pow, e,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_cast

end ABCHeight.WideCap
