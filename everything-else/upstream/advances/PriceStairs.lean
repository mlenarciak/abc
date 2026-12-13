module

public import WireExact
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
Sharp logarithmic order for arbitrary placed tensors. The example uses
only two sites, a triangular integer matrix and a rank-one approximation.
-/

@[expose] public section
noncomputable section

namespace ABCHeight.Tilt

open Real NumberField Matrix
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.HeightPrice
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N m : ℕ}

def stairs (K : Type) [Field K] (N m : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) K :=
  Matrix.of fun i j => if i ≤ j then (m:K)^(j.val-i.val) else 0

def roof (K : Type) [Field K] (N m : ℕ) : Fin (N+1) × Fin (N+1) → K :=
  fun (i,j) => ((m:K)^i.val)⁻¹ * (m:K)^j.val

omit [NumberField K] in
lemma unit_det : (stairs K N m).det = 1 := by
  have hh : (stairs K N m).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [stairs,not_le.mpr h]
  rw [det_of_isUpperTriangular hh]
  simp [stairs]

theorem finite_stairs (w : FinPlace K) (i j : Fin (N+1)) :
    w.abv ((stairs K N m) i j) ≤ 1 := by
  apply (FinPlace.isIntegral_iff _).mp _ w
  simp only [stairs, Matrix.of_apply]
  split
  · exact (isIntegral_natCast (R := ℤ) m).pow _
  · exact isIntegral_zero

omit [NumberField K] in
lemma size_stairs (hm : 1 ≤ m) (w : InfinitePlace K) (i j : Fin (N+1)) :
    w ((stairs K N m) i j) ≤ exp (N * log (m:ℝ)) := by
  have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rw [exp_nat_mul, exp_log (by linarith)]
  simp only [stairs, Matrix.of_apply]
  split
  · rw [map_pow, InfinitePlace.map_natCast]
    exact pow_le_pow_right₀ hr (by omega)
  · rw [map_zero]
    positivity

lemma arch_stairs (hm : 1 ≤ m) (w : InfinitePlace K) (i j : Fin (N+1)) :
    w ((stairs K N m) i j - roof K N m (i,j)) ≤ exp (-log (m:ℝ)) := by
  have hn : (m:K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  simp only [stairs, Matrix.of_apply, roof]
  split
  · rename_i h
    rw [pow_sub₀ _ hn (Fin.le_iff_val_le_val.mp h), mul_comm, sub_self, map_zero]
    exact (exp_pos _).le
  · rename_i h
    have hh (z : K) : w (-z) = w z := w.val.map_neg z
    rw [zero_sub, hh, map_mul, map_inv₀, map_pow, map_pow, InfinitePlace.map_natCast,
      exp_neg, exp_log (by linarith)]
    rw [← div_eq_inv_mul, ← one_div (m:ℝ), div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_succ]
    exact pow_le_pow_right₀ hr (show j.val + 1 ≤ i.val by omega)

/-- Any uniform bound at two prescribed points, even when all approximants
have price at most zero. -/
def OnWire (P : ColdPrice K) (A B : Plane) (ζ L : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (T : I × I → K) (h : ℝ) (a : Place K → ℝ),
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ*h → log (Nat.card (I × I)) ≤ ζ*h/8 →
    Gauge.Light a → Gauge.mean a ≤ -ζ*h/2 →
    (∀ v : Place K, ∀ x, v.abv (T x) ≤ exp (Gauge.arch v (10*h))) →
    (∀ v : Place K, ∃ Y, P.val (Layout.wire A B I) Y ≤ 0 ∧
        ∀ x, v.abv ((T-Y) x) ≤ exp (a v)) →
    P.val (Layout.wire A B I) T ≤ ↑L

theorem on_wire_lower {P : ColdPrice K} {A B : Plane} {ζ L : ℝ}
    (hP : OnWire P A B ζ L) (hz : 0 < ζ) (hu : ζ ≤ 1)
    (hN : 3 ≤ N) (hn : (N:ℝ)*ζ ≤ 20) :
    dist A B * log ((N:ℝ)+1) ≤ L := by
  let m := (N+1)^8
  let h := 2*log m/ζ
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have he : ζ*h = 2*log m := by unfold h; field_simp
  have hl : log m = 8*log ((N:ℝ)+1) := by
    unfold m
    push_cast
    rw [log_pow]
    norm_num
  have ha : 1 ≤ log ((N:ℝ)+1) := (le_log_iff_exp_le (by positivity)).mpr
    (exp_one_lt_three.le.trans (by have : (3:ℝ) ≤ N := (by exact_mod_cast hN); linarith))
  have hs : N * log m ≤ 10*h := by
    rw [show 10*h = (20*log m)/ζ by unfold h;ring,le_div_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ log m by linarith)]
  have href := hasMean_arch (P := Place K) (-log m)
  have hc : log (Nat.card (Fin (N+1) × Fin (N+1))) ≤ ζ*h/8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, he, hl]
    push_cast
    rw [log_mul (by positivity) (by positivity)]
    linarith
  have hga : Gauge.mean (fun v : Place K => Gauge.arch v (-log m)) ≤ -ζ*h/2 := by
    rw [href.2, neg_mul, he]
    linarith
  have hT : ∀ (v : Place K) (x : Fin (N+1) × Fin (N+1)),
      v.abv (array (stairs K N m) x) ≤ exp (Gauge.arch v (10*h)) := by
    rintro (w | w) ⟨i,j⟩
    · rw [ga_inf]
      exact (size_stairs hm w i j).trans (exp_le_exp.mpr hs)
    · rw [ga_fin, exp_zero]
      exact finite_stairs w i j
  have hY : ∀ v : Place K, ∃ Y, P.val (Layout.wire A B (Fin (N+1))) Y ≤ 0 ∧
      ∀ x, v.abv ((array (stairs K N m)-Y) x) ≤ exp (Gauge.arch v (-log m)) := by
    rintro (w | w)
    · refine ⟨roof K N m, pure_price (I := Fin (N+1)) P A B (fun i => ((m:K)^i.val)⁻¹)
        (fun j => (m:K)^j.val), ?_⟩
      rintro ⟨i,j⟩
      rw [ga_inf]
      exact arch_stairs hm w i j
    · refine ⟨0, by simp, ?_⟩
      rintro ⟨i,j⟩
      rw [sub_zero, ga_fin, exp_zero]
      exact finite_stairs w i j
  have hh := hP _ _ h _ hz hu (by linarith) hc href.1 hga hT hY
  rw [matrix_price P A B (by rw [unit_det]; exact isUnit_one), WithBot.coe_le_coe, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hh
  push_cast at hh
  exact hh

theorem logarithm_needed {P : ColdPrice K} {A B : Plane} {ζ L : ℝ}
    (hP : OnWire P A B ζ L) (hz : 0 < ζ) (hu : ζ ≤ 1) :
    dist A B * log (20/ζ) ≤ L := by
  let N := ⌊20/ζ⌋₊
  have hn : (N:ℝ)*ζ ≤ 20 := (le_div_iff₀ hz).mp (Nat.floor_le (by positivity))
  have hl : 3 ≤ N := Nat.le_floor ((le_div_iff₀ hz).mpr (by push_cast; linarith))
  refine le_trans ?_ (on_wire_lower hP hz hu hl hn)
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (Nat.lt_floor_add_one (20/ζ)).le) dist_nonneg

#print axioms logarithm_needed

end ABCHeight.Tilt
