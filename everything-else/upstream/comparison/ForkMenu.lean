module

public import ForkRanks
public import PriceNoMenu
import all PriceNoMenu
import Mathlib.Tactic.LinearCombination

/-!
Any rule depending only on the three flattening ranks fails a uniform
placewise menu if it prices the shared label strictly above two wires
per logarithmic copy. No linearity, multiplicativity or continuity of
the rank rule is assumed. The rule may also depend on ambient shape.
-/

noncomputable section
namespace ABCHeight.Cuts

open Matrix Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {n k : ℕ}

@[expose] public section

abbrev Rule (K : Type) := ∀ n : ℕ, (Cube n → K) → WithBot ℝ

def CubeMenu (P : Rule K) (C : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (T : Cube n → K) (h p : ℝ) (g : Place K → ℝ),
    16 ≤ h → log (Nat.card (Cube n)) ≤ h/8 →
    Gauge.Light g → Gauge.mean g ≤ -h/2 →
    (∀ v : Place K, ∀ x, v.abv (T x) ≤ exp (Gauge.arch v (10*h))) →
    (∀ v : Place K, ∃ Y : Cube n → K, P n Y ≤ ↑p ∧
      ∀ x, v.abv ((T-Y) x) ≤ exp (g v)) →
    P n T ≤ ↑(p+C)

def RankOnly (P : Rule K) : Prop :=
  ∀ (n : ℕ) [NeZero n] (T U : Cube n → K), profile T = profile U → P n T = P n U

end

variable [NeZero n] {C p : ℝ} {P : Rule K}

private lemma alternatives
    (hz : P n 0 ≤ ↑p) (hl : ∀ x : K, x ≠ 0 → P n (fork x 0) ≤ ↑p)
    (hr : ∀ y : K, y ≠ 0 → P n (fork 0 y) ≤ ↑p)
    (hk : 16 ≤ (k:ℝ)) (v : Place K) :
    ∃ Y : Cube n → K, P n Y ≤ ↑p ∧ ∀ z,
      v.abv (((fork ((2:K)^k) (3^k):Cube n → K)-Y) z) ≤
        exp (log (v.abv (6^k)) + Gauge.arch v (-(k:ℝ)/2)) := by
  cases v with
  | inf w =>
    refine ⟨0,hz,?_⟩
    intro z
    rw [sub_zero,Gauge.arch_eq (by simp)]
    exact arch_upper hk w z
  | fin v =>
    have hv : v.abv (6^k) = v.abv ((2:K)^k) * v.abv (3^k) := by
      rw [show (6:K)=2*3 by norm_num,mul_pow,map_mul]
    rw [split]
    rcases unit_choice v with h|h
    · refine ⟨fork (2^k) 0,hl _ (by norm_num),?_⟩
      intro z
      rw [add_sub_cancel_left,Gauge.arch_eq_zero (by simp),add_zero]
      refine le_trans ?_ (Real.le_exp_log _)
      rw [Place.abv_fin,hv,map_pow,h,one_pow,one_mul]
      simp only [fork,ite_self,zero_add]
      split
      · exact le_rfl
      · rw [map_zero]; exact v.abv.nonneg _
    · refine ⟨fork 0 (3^k),hr _ (by norm_num),?_⟩
      intro z
      rw [add_sub_cancel_right,Gauge.arch_eq_zero (by simp),add_zero]
      refine le_trans ?_ (Real.le_exp_log _)
      rw [Place.abv_fin,hv,map_pow _ (3:K),h,one_pow,mul_one]
      simp only [fork,ite_self,add_zero]
      split
      · exact le_rfl
      · rw [map_zero]; exact v.abv.nonneg _


/-- One application of the menu is enough to compare the shared label
with the two wire tensors whenever the price depends only on ranks. -/
public theorem rank_fork_bound (h : CubeMenu P C) (hP : RankOnly P)
    (hz : P n 0 ≤ ↑p) (hl : P n (fork 1 0) ≤ ↑p) (hr : P n (fork 0 1) ≤ ↑p) :
    P n ghz ≤ ↑(p+C) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16 + 8*log (Nat.card (Cube n)))
  have hh : 16 ≤ (k:ℝ) := by linarith only [hk,log_natCast_nonneg (Nat.card (Cube n))]
  have hl' (x : K) (hx : x ≠ 0) : P n (fork x 0) ≤ ↑p := by
    rwa [hP n (fork x 0) (fork 1 0) (by rw [profile_left hx,profile_left one_ne_zero])]
  have hr' (y : K) (hy : y ≠ 0) : P n (fork 0 y) ≤ ↑p := by
    rwa [hP n (fork 0 y) (fork 0 1) (by rw [profile_right hy,profile_right one_ne_zero])]
  have he := h n (fork ((2:K)^k) (3^k)) k p _
    hh (by linarith only [hk])
    ((Gauge.light_log ((6:K)^k)).add (Gauge.light_arch (-(k:ℝ)/2))) (by
      rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _), Gauge.product_formula,
        Gauge.mean_arch,zero_add])
    (data_bound hh)
    (alternatives hz hl' hr' hh)
  have h₀ : (2:K)^k+(3:K)^k ≠ 0 := by
    exact_mod_cast (show (2:ℕ)^k+3^k ≠ 0 by positivity)
  have hrank : profile (fork ((2:K)^k) (3^k) : Cube n → K) =
      profile (ghz : Cube n → K) := by
    rw [profile_both (by norm_num) (by norm_num) h₀,profile_ghz]
  rwa [← hP n _ _ hrank]

/-- The gap may include arbitrary uniform calibration errors. -/
public theorem no_profile_menu_bounded {u v w D : ℝ} (hP : RankOnly P)
    (hu : 0 ≤ u) (_hv : 0 ≤ v) (hw : max u v < w) (hd : 0 ≤ D)
    (h₀ : ∀ n [NeZero n], P n 0 ≤ 0)
    (hl : ∀ n [NeZero n], P n (fork 1 0) ≤ ↑(u*log n+D))
    (hr : ∀ n [NeZero n], P n (fork 0 1) ≤ ↑(v*log n+D))
    (hg : ∀ n [NeZero n], ↑(w*log n-D) ≤ P n ghz) :
    ¬ CubeMenu P C := by
  intro menu
  obtain ⟨r,h₁⟩ := exists_nat_gt (exp ((C+2*D)/(w-max u v)))
  have hr' : 0 < (r:ℝ) := (exp_pos _).trans h₁
  let _ : NeZero r := ⟨(Nat.cast_pos.mp hr').ne'⟩
  have h₂ : C+2*D < log r * (w-max u v) :=
    (div_lt_iff₀ (sub_pos.mpr hw)).mp ((lt_log_iff_exp_lt hr').mpr h₁)
  have ht := log_natCast_nonneg r
  let p := max u v*log r + D
  have hh₀ : P r 0 ≤ ↑p := (h₀ r).trans (WithBot.coe_nonneg.mpr (by unfold p; positivity))
  have hh₁ : P r (fork 1 0) ≤ ↑p := (hl r).trans (WithBot.coe_le_coe.mpr
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) ht) le_rfl))
  have hh₂ : P r (fork 0 1) ≤ ↑p := (hr r).trans (WithBot.coe_le_coe.mpr
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_right ..) ht) le_rfl))
  have h := WithBot.coe_le_coe.mp ((hg r).trans (rank_fork_bound menu hP hh₀ hh₁ hh₂))
  unfold p at h
  linarith only [h,h₂]

public theorem no_profile_menu {u v w : ℝ} (hP : RankOnly P)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : max u v < w)
    (h₀ : ∀ n [NeZero n], P n 0 ≤ 0)
    (hl : ∀ n [NeZero n], P n (fork 1 0) = ↑(u*log n))
    (hr : ∀ n [NeZero n], P n (fork 0 1) = ↑(v*log n))
    (hg : ∀ n [NeZero n], P n ghz = ↑(w*log n)) :
    ¬ CubeMenu P C := by
  refine no_profile_menu_bounded hP hu hv hw le_rfl h₀ ?_ ?_ ?_ <;> intro n _
  · rw [hl,add_zero]
  · rw [hr,add_zero]
  · rw [hg,sub_zero]

#print axioms no_profile_menu
end ABCHeight.Cuts
