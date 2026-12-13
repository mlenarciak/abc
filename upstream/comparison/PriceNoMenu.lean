module

public import PriceCuts
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-!
The placewise menu is strictly more than congruence transfer.
Even the weakest uniform test with saving fraction one fails for any
nonnegative combination of two distinct three-leg log ranks.
-/

noncomputable section
namespace ABCHeight.Cuts

open Matrix Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {n k : ℕ}

@[expose] public def UnitMenu (K : Type) [Field K] [NumberField K] (a b c C : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (T : Cube n → K) (h p : ℝ) (g : Place K → ℝ),
    16 ≤ h → log (Nat.card (Cube n)) ≤ h/8 →
    Gauge.Light g → Gauge.mean g ≤ -h/2 →
    (∀ v : Place K, ∀ x, v.abv (T x) ≤ exp (Gauge.arch v (10*h))) →
    (∀ v : Place K, ∃ Y : Cube n → K, cost a b c Y ≤ p ∧
      ∀ x, v.abv ((T-Y) x) ≤ exp (g v)) →
    cost a b c T ≤ p+C

private lemma padding (hk : 16 ≤ (k:ℝ)) :
    2*(3:ℝ)^k ≤ exp (log ((6:ℝ)^k) + -(k:ℝ)/2) ∧
    exp (log ((6:ℝ)^k) + -(k:ℝ)/2) ≤ exp (10*(k:ℝ)) := by
  constructor
  · rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_pow,show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [hk,mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (show 0 ≤ (k:ℝ)-1 by linarith)]
  · rw [exp_le_exp,log_pow]
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)) (Nat.cast_nonneg k),hk]

private lemma unit_choice (v : FinPlace K) :
    v.abv (2:K) = 1 ∨ v.abv (3:K) = 1 := by
  have h (p : ℕ) (hp : p.Prime) (hne : v.resPrime.val ≠ p) : v.abv (p:K) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K)]
    exact (v.abv_eq_one_iff _).mpr (fun hm => hne ((v.prime_mem_iff p hp).mp hm))
  by_cases hv : v.resPrime.val = 2
  · exact Or.inr (by simpa using h 3 (by decide) (by omega))
  · exact Or.inl (by simpa using h 2 (by decide) hv)

variable [NeZero n]

omit [NumberField K] in
private lemma arch_upper (hk : 16 ≤ (k:ℝ)) (w : InfinitePlace K) (z : Cube n) :
    w (fork ((2:K)^k) (3^k) z) ≤ exp (log (w ((6:K)^k)) + -(k:ℝ)/2) := by
  have he (m : ℕ) : w ((m:K)^k) = (m:ℝ)^k := by rw [map_pow,w.map_natCast]
  have h₂ : w ((2:K)^k) = (2:ℝ)^k := by simpa using he 2
  have h₃ : w ((3:K)^k) = (3:ℝ)^k := by simpa using he 3
  have h₆ : w ((6:K)^k) = (6:ℝ)^k := by simpa using he 6
  rw [h₆]
  refine le_trans ?_ (padding hk).1
  unfold fork
  refine le_trans (w.val.add_le _ _) ?_
  have h₂₃ : (2:ℝ)^k ≤ 3^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [two_mul]
  apply add_le_add
  · split
    · exact h₂.le.trans h₂₃
    · rw [map_zero]; positivity
  · split
    · exact h₃.le
    · rw [map_zero]; positivity

private lemma data_bound (hk : 16 ≤ (k:ℝ)) (v : Place K) (z : Cube n) :
    v.abv (fork ((2:K)^k) (3^k) z) ≤ exp (Gauge.arch v (10*(k:ℝ))) := by
  cases v with
  | inf w =>
    rw [Gauge.arch_eq (by simp)]
    have hh := arch_upper hk w z
    have h₆ : w ((6:K)^k) = (6:ℝ)^k := by
      simpa using (show w (((6:ℕ):K)^k) = ((6:ℕ):ℝ)^k by rw [map_pow,w.map_natCast])
    rw [h₆] at hh
    exact hh.trans (padding hk).2
  | fin v =>
    rw [Gauge.arch_eq_zero (by simp),exp_zero]
    apply (FinPlace.isIntegral_iff _).mp _ v
    unfold fork
    have hi (m : ℕ) : IsIntegral ℤ ((m:K)^k) := (isIntegral_natCast _).pow _
    have h₂ : IsIntegral ℤ ((2:K)^k) := by simpa using hi 2
    have h₃ : IsIntegral ℤ ((3:K)^k) := by simpa using hi 3
    split_ifs <;> first | exact h₂.add h₃ | exact h₂.add isIntegral_zero |
      exact IsIntegral.add isIntegral_zero h₃ | exact IsIntegral.add isIntegral_zero isIntegral_zero

private lemma options {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : (a+c)*log n ≤ p) (hp' : (b+c)*log n ≤ p)
    (hk : 16 ≤ (k:ℝ)) (v : Place K) :
    ∃ Y : Cube n → K, cost a b c Y ≤ p ∧ ∀ z,
      v.abv (((fork ((2:K)^k) (3^k):Cube n → K)-Y) z) ≤
        exp (log (v.abv (6^k)) + Gauge.arch v (-(k:ℝ)/2)) := by
  cases v with
  | inf w =>
    refine ⟨0,?_,?_⟩
    · rw [cost_zero]
      exact le_trans (mul_nonneg (by positivity) (log_natCast_nonneg _)) hp
    · intro z
      rw [sub_zero,Gauge.arch_eq (by simp)]
      exact arch_upper hk w z
  | fin v =>
    have hv : v.abv (6^k) = v.abv ((2:K)^k) * v.abv (3^k) := by
      rw [show (6:K)=2*3 by norm_num,mul_pow,map_mul]
    rw [split]
    rcases unit_choice v with h|h
    · refine ⟨fork (2^k) 0,(cost_left ha hb hc _).trans hp',?_⟩
      intro z
      rw [add_sub_cancel_left,Gauge.arch_eq_zero (by simp),add_zero]
      refine le_trans ?_ (Real.le_exp_log _)
      rw [Place.abv_fin,hv,map_pow,h,one_pow,one_mul]
      simp only [fork,ite_self,zero_add]
      split
      · exact le_rfl
      · rw [map_zero]; exact v.abv.nonneg _
    · refine ⟨fork 0 (3^k),(cost_right ha hb hc _).trans hp,?_⟩
      intro z
      rw [add_sub_cancel_right,Gauge.arch_eq_zero (by simp),add_zero]
      refine le_trans ?_ (Real.le_exp_log _)
      rw [Place.abv_fin,hv,map_pow _ (3:K),h,one_pow,mul_one]
      simp only [fork,ite_self,add_zero]
      split
      · exact le_rfl
      · rw [map_zero]; exact v.abv.nonneg _

/-- Two positive cut weights give price jumps exceeding every fixed menu toll. -/
public theorem no_menu (K : Type) [Field K] [NumberField K] {a b c C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : ¬ UnitMenu K a b c C := by
  intro menu
  obtain ⟨r,h₁⟩ := exists_nat_gt (exp (C/min a b))
  have hr : 0 < (r:ℝ) := (exp_pos _).trans h₁
  let _ : NeZero r := ⟨(Nat.cast_pos.mp hr).ne'⟩
  have h₂ : C < log r * min a b := (div_lt_iff₀ (lt_min ha hb)).mp
    ((lt_log_iff_exp_lt hr).mpr h₁)
  obtain ⟨k,hk⟩ := exists_nat_gt (16 + 8*log (Nat.card (Cube r)))
  have hh : 16 ≤ (k:ℝ) := by linarith only [hk,log_natCast_nonneg (Nat.card (Cube r))]
  let p := max ((a+c)*log r) ((b+c)*log r)
  have he := menu r (fork ((2:K)^k) (3^k)) k p _
    hh (by linarith only [hk])
    ((Gauge.light_log ((6:K)^k)).add (Gauge.light_arch (-(k:ℝ)/2))) (by
      rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _), Gauge.product_formula,
        Gauge.mean_arch,zero_add])
    (data_bound hh)
    (options ha.le hb.le hc (le_max_left ..) (le_max_right ..) hh)
  have h₀ : (2:K)^k+(3:K)^k ≠ 0 := by
    exact_mod_cast (show (2:ℕ)^k+3^k ≠ 0 by positivity)
  rw [cost_fork _ _ _ (by norm_num) (by norm_num) h₀] at he
  unfold p at he
  rcases max_choice ((a+c)*log r) ((b+c)*log r) with h|h
  · rw [h] at he
    linarith only [he,h₂,mul_le_mul_of_nonneg_left (min_le_right a b) (log_natCast_nonneg r)]
  · rw [h] at he
    linarith only [he,h₂,mul_le_mul_of_nonneg_left (min_le_left a b) (log_natCast_nonneg r)]

#print axioms no_menu
end ABCHeight.Cuts
