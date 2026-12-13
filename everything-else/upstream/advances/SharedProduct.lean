module

public import SharedSlope
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
Sharp logarithmic order for arbitrary placed tensors. The example uses
an arbitrary number of sites and one simple high-dimensional tensor.
-/

@[expose] public section
noncomputable section

namespace ABCHeight.Tilt.Sphere

open Real NumberField Matrix
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.HeightPrice
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N m : ℕ}

variable {I : Type} [Fintype I]

def product (K : Type) [Field K] (I : Type) [Fintype I] (N m : ℕ) (x : Legs I N) : K :=
  ((m:K)^right x)⁻¹ * (m:K)^left x

omit [NumberField K] in
lemma product_price (P : ColdPrice K) (f : Option I → Plane) :
    P.val (Layout.shared f (Fin (N+1))) (product K I N m) ≤ 0 := by
  refine P.val_pure_le_zero ?_ (fun _ => trivAV_le_one _)
  have he : product K I N m = fun x : Legs I N =>
      ((m:K)^right x)⁻¹ * ∏ i : I, (m:K)^(x (some i)).val := by
    funext x
    rw [product,left,Finset.prod_pow_eq_pow_sum]
  rw [he]
  refine Layout.Pure.mul (Layout.At.pure (s:=f none) ?_)
    (Layout.pure_prod (fun i _ => Layout.At.pure (s:= f (some i)) ?_))
  · intro x y h
    dsimp only [right]
    rw [h none rfl]
  · intro x y h
    dsimp only
    rw [h (some i) rfl]

lemma finite_corner (w : FinPlace K) (x : Legs I N) :
    w.abv (corner K I N m x) ≤ 1 := by
  apply (FinPlace.isIntegral_iff _).mp _ w
  unfold corner
  split
  · exact (isIntegral_natCast (R := ℤ) m).pow _
  · exact isIntegral_zero

omit [NumberField K] in
lemma size_corner (hm : 1 ≤ m) (w : InfinitePlace K) (x : Legs I N) :
    w (corner K I N m x) ≤ exp (Fintype.card I * N * log (m:ℝ)) := by
  have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rw [← Nat.cast_mul, exp_nat_mul, exp_log (by linarith)]
  unfold corner
  split
  · rw [map_pow, InfinitePlace.map_natCast]
    apply pow_le_pow_right₀ hr
    refine le_trans (Nat.sub_le ..) ?_
    unfold left
    exact (Finset.sum_le_sum (fun (i:I) _ => Nat.le_of_lt_succ (x (some i)).isLt)).trans
      (by simp)
  · rw [map_zero]
    positivity

lemma arch_corner (hm : 1 ≤ m) (w : InfinitePlace K) (x : Legs I N) :
    w (corner K I N m x - product K I N m x) ≤ exp (-log (m:ℝ)) := by
  have hn : (m:K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  unfold corner product
  split
  · rename_i h
    rw [pow_sub₀ _ hn h, mul_comm, sub_self, map_zero]
    exact (exp_pos _).le
  · rename_i h
    have hh (z : K) : w (-z) = w z := w.val.map_neg z
    rw [zero_sub, hh, map_mul, map_inv₀, map_pow, map_pow, InfinitePlace.map_natCast,
      exp_neg, exp_log (by linarith)]
    rw [← div_eq_inv_mul, ← one_div (m:ℝ), div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hr (Nat.lt_of_not_ge h)

/-- The subcase where there is one index at each prescribed site
and all approximants have price at most zero. -/
def OnSites (P : ColdPrice K) (f : Option I → Plane) (ζ L : ℝ) : Prop :=
  ∀ (N : ℕ) (T : Legs I N → K) (h : ℝ) (a : Place K → ℝ),
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ*h → log (Nat.card (Legs I N)) ≤ ζ*h/8 →
    Gauge.Light a → Gauge.mean a ≤ -ζ*h/2 →
    (∀ v : Place K, ∀ x, v.abv (T x) ≤ exp (Gauge.arch v (10*h))) →
    (∀ v : Place K, ∃ Y, P.val (Layout.shared f (Fin (N+1))) Y ≤ 0 ∧
        ∀ x, v.abv ((T-Y) x) ≤ exp (a v)) →
    P.val (Layout.shared f (Fin (N+1))) T ≤ ↑L

theorem on_sites_lower {P : ColdPrice K} {f : Option I → Plane} {ζ L : ℝ}
    (hP : OnSites P f ζ L) (hz : 0 < ζ) (hu : ζ ≤ 1)
    (hn : (Fintype.card I:ℝ)*N*ζ ≤ 20) :
    Flat.width (Finset.univ.image f) * log ((N:ℝ)+1) ≤ L := by
  obtain ⟨m,hm⟩ := exists_nat_gt
    (exp (max 8 (4 * log (Nat.card (Legs I N)))))
  have hm' : 0 < (m:ℝ) := lt_trans (exp_pos _) hm
  have hh := (lt_log_iff_exp_lt hm').mpr hm
  rw [max_lt_iff] at hh
  have hm₀ : 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hm')
  let h := 2*log m/ζ
  have he : ζ*h = 2*log m := by unfold h; field_simp
  have hs : Fintype.card I*N * log m ≤ 10*h := by
    rw [show 10*h = (20*log m)/ζ by unfold h;ring,le_div_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ log m by linarith [hh.1])]
  have href := hasMean_arch (P := Place K) (-log m)
  have hc : log (Nat.card (Legs I N)) ≤ ζ*h/8 := by linarith only [hh.2,he]
  have hga : Gauge.mean (fun v : Place K => Gauge.arch v (-log m)) ≤ -ζ*h/2 := by
    rw [href.2, neg_mul, he]
    linarith
  have hT : ∀ (v : Place K) (x : Legs I N),
      v.abv (corner K I N m x) ≤ exp (Gauge.arch v (10*h)) := by
    rintro (w | w) x
    · rw [ga_inf]
      exact (size_corner hm₀ w x).trans (exp_le_exp.mpr hs)
    · rw [ga_fin, exp_zero]
      exact finite_corner w x
  have hY : ∀ v : Place K, ∃ Y, P.val (Layout.shared f (Fin (N+1))) Y ≤ 0 ∧
      ∀ x, v.abv ((corner K I N m-Y) x) ≤ exp (Gauge.arch v (-log m)) := by
    rintro (w | w)
    · refine ⟨product K I N m, product_price P f, ?_⟩
      intro x
      rw [ga_inf]
      exact arch_corner hm₀ w x
    · refine ⟨0, by simp, ?_⟩
      intro x
      rw [sub_zero, ga_fin, exp_zero]
      exact finite_corner w x
  have hb := hP _ _ h _ hz hu (by linarith only [hh.1,he]) hc href.1 hga hT hY
  exact WithBot.coe_le_coe.mp ((corner_lower P f).trans hb)

#print axioms on_sites_lower

end ABCHeight.Tilt.Sphere
