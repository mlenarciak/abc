module

public import PriceEuclidean
import all OAI.NumberTheory.ABC.HeightPrice.Menu
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Stability

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice


/- The entry estimate follows HeightPrice/Menu.lean in OpenAI/math,
revision 0a7d702, Apache-2.0, now charging half the logarithmic size. -/

variable {K X : Type} [Field K] [NumberField K] [Finite X] {H : ColdPrice K}

private theorem exact_entries {v : Place K} {T : X → K} {a e : ℝ}
    (h : ∀ x, v.abv (T x) ≤ exp a)
    (hcard : log (Nat.card X) ≤ 2*e) :
    Bound v T (a + Gauge.arch v e) := by
  cases v with
  | fin v =>
    rw [ga_fin, add_zero]
    exact h
  | inf w =>
    rw [ga_inf]
    have hN : (Nat.card X : ℝ) ≤ (exp e) ^ 2 := by
      rw [← exp_nat_mul]
      exact le_trans (le_exp_log _) (exp_le_exp.mpr (by push_cast; linarith))
    let := Fintype.ofFinite X
    rw [Bound, archEu, finsum_eq_sum_of_fintype]
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [add_comm, exp_add, mul_pow]
    calc
      _ ≤ ∑ _x : X, (exp a) ^ 2 := Finset.sum_le_sum fun x _ =>
        pow_le_pow_left₀ (w.val.nonneg _) (by
          simpa only [InfinitePlace.coe_apply, Place.abv_inf] using h x) _
      _ = Nat.card X * (exp a) ^ 2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)

/-- Same hypotheses as HeightPrice.Menu, with an explicit smaller fee. -/
public theorem sharp (h₀ : EuclideanMenu H)
    {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (hh : 16 ≤ ζ * h)
    (hcard : log (Nat.card X) ≤ ζ * h / 8)
    (ha : Gauge.Light a) (hmean : Gauge.mean a ≤ -ζ * h / 2)
    (hT : ∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h)))
    (hy : ∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T-Y) x) ≤ exp (a v)) :
    H.val L T ≤ ↑(p + (2*toll s+1)*112/(3*ζ)) := by
  have hh₀ : 0 < h := pos_of_mul_pos_right (by linarith only [hh]) hz.le
  let e := ζ*h/16
  let S := -(Gauge.mean a+e)
  let B := 10*h+e
  have he : log (Nat.card X) ≤ 2*e := by unfold e; linarith only [hcard]
  have hS : 7*ζ*h/16 ≤ S := by unfold S e; linarith only [hmean]
  have hs₀ : 3 < S := by linarith only [hS,hh]
  have hb₀ : 0 ≤ B := by unfold B e; positivity
  have hA := ha.hasMean.add (Gauge.hasMean_arch e)
  have hB := (Gauge.hasMean_arch (P:=Place K) (10*h)).add (Gauge.hasMean_arch e)
  have hi (x) : IsIntegral ℤ (T x) :=
    (FinPlace.isIntegral_iff _).mpr fun v => by simpa [ga_fin] using hT (.fin v) x
  have hlow : Gauge.HasMean (fun v => a v + Gauge.arch v e) (-S) := by
    unfold S
    rw [neg_neg]
    exact hA
  refine le_trans (h₀ L s hs hL T hi B S p hb₀ hs₀ _ _ hlow hB
    (fun v => exact_entries (hT v) he) ?_) ?_
  · intro v
    obtain ⟨Y,hY,hv⟩ := hy v
    exact ⟨Y,hY,exact_entries hv he⟩
  · have hg : (S+B)/(S-5/2) ≤ 112/(3*ζ) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have hs₁ : ζ*S ≤ S := mul_le_of_le_one_left (by linarith only [hs₀]) hz'
      have hs₂ : ζ*e ≤ e := mul_le_of_le_one_left (by unfold e; positivity) hz'
      unfold B
      unfold e at *
      linarith only [hh,hS,hs₁,hs₂]
    rw [WithBot.coe_le_coe,mul_div_assoc,mul_div_assoc]
    have := toll_nonneg H hs
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))

#print axioms sharp
end ABCHeight.Stability
