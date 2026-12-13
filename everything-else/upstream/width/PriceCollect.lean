module

public import PriceTilt
import all OAI.NumberTheory.ABC.HeightPrice.Offers
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import Mathlib.Tactic

/-!
Collect equal tensor words before taking their cold price.

The high part of ((T−U)+U)^n has many coincident terms in the T,U basis.
All multiplicities and signs of a given final word can be collected into
one field scalar, at zero cold price cost. This removes the (1+x) term
in the tilted generating function, replacing 1+(1+t)x by 1+tx.
Uses the split from OpenAI, openai/math 0a7d702, HeightPrice/Offers and
Price/Height/Amp, Apache-2.0.
-/

@[expose] public section
noncomputable section

namespace ABCHeight.Tilt.Collect

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K X : Type} [Field K] {n : ℕ} {θ : ℝ}

def letter (K : Type) [Field K] (a b : Bool) : K :=
  cond a (cond b 1 0) (cond b (-1) 1)

def factor (K : Type) [Field K] (f g : Fin n → Bool) : K :=
  ∏ i, letter K (f i) (g i)

private lemma factor_low (f g : Fin n → Bool) (hc : count g < count f) :
    factor K f g = 0 := by
  by_contra hn
  apply hc.not_ge
  unfold count
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : letter K (f i) (g i) ≠ 0 := fun h =>
    hn (Finset.prod_eq_zero (Finset.mem_univ i) h)
  cases hf : f i <;> cases hg : g i <;> simp [hf,hg,letter] at hi ⊢

def word (T U : X → K) (f : Fin n → Bool) : (Fin n → X) → K :=
  tpi (fun i => cond (f i) U T)

lemma word_sub (T U : X → K) (f : Fin n → Bool) :
    word (T-U) U f = ∑ g, factor K f g • word T U g := by
  funext x
  have he (i : Fin n) : cond (f i) U (T-U) (x i) =
      ∑ b : Bool, letter K (f i) b * cond b U T (x i) := by
    cases f i <;> simp [letter]
    ring
  simp only [word, tpi_apply, he, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, factor, Finset.prod_mul_distrib]

/-- Every surviving word has at least nθ letters U. -/
private theorem regroup (T U : X → K) (n : ℕ) (θ : ℝ) :
    ∃ c : (Fin n → Bool) → K,
      (∀ g, count g < n*θ → c g = 0) ∧
      cut T U n θ = ∑ g, c g • word T U g := by
  refine ⟨fun g => ∑ f, if ¬ count f < n*θ then factor K f g else 0, ?_, ?_⟩
  · intro g hg
    refine Finset.sum_eq_zero fun f _ => ?_
    split
    · rename_i hf
      exact factor_low f g (hg.trans_le (not_lt.mp hf))
    · rfl
  · unfold cut high part
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm (f := fun g f =>
      (if ¬ count f < n*θ then factor K f g else 0) • word T U g)]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : count f < n*θ
    · simp [h]
    · simpa only [h, not_false_eq_true, ite_true, word] using word_sub T U f

variable [Finite X] {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X}
    {T U : X → K} {h b : ℝ}

/-- The binary price tilt after collection has no extra cost on T. -/
theorem tilted_collect (n : ℕ) (θ : ℝ)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {q : ℝ} (hq : 0 ≤ q) (hT : H.val L T ≤ ↑h) (hU : H.val L U ≤ ↑b) :
    H.val (L.pow n) (cut T U n θ) ≤
      n • soft (Flat.width s) (fun d : Bool => (↑(cond d (b + q) h) : WithBot ℝ))
        + ↑(-(n * θ * q)) := by
  obtain ⟨c,hc,he⟩ := regroup T U n θ
  rw [he]
  refine (H.val_sum_le_soft hs ((L.supp_pow n).trans hL) _).trans ?_
  rw [nsmul_soft, ← soft_add_const]
  refine soft_mono (H.width_nonneg _ hs) (fun f => ?_)
  by_cases hf : count f < n*θ
  · simp [hc f hf]
  have hh : ∑ i, cond (f i) b h ≤
      (∑ i, cond (f i) (b + q) h) + -(n * θ * q) := by
    have hu (d : Bool) : cond d (b + q) h = cond d b h + cond d (1:ℝ) 0 * q := by
      cases d <;> simp
    simp_rw [hu]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hd := mul_le_mul_of_nonneg_right (not_lt.mp hf) hq
    unfold count at hd
    linarith only [hd]
  rw [← WithBot.coe_sum, ← WithBot.coe_add]
  refine (fee_smul_le ..).trans (le_trans ?_ (WithBot.coe_le_coe.mpr hh))
  rw [WithBot.coe_sum, word, Layout.pow, H.val_tpi]
  refine Finset.sum_le_sum (fun i _ => ?_)
  cases f i
  · exact hT
  · exact hU

/-- Only one tilted contribution per copy of U. -/
theorem cut_price_collect (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : 0 < Flat.width s) {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t)
    (hT : H.val L T ≤ ↑h) (hU : H.val L U ≤ ↑(h + Flat.width s * log x))
    (n : ℕ) (θ : ℝ) :
    H.val (L.pow n) (cut T U n θ) ≤
     ↑((n:ℝ) * h - n * (Flat.width s * (θ * log t - log (1+t*x)))) := by
  let w := Flat.width s
  have ht' : 0 < t := by linarith
  have hf : 0 < 1+t*x := by positivity
  have hh := binary hw h ((h+w*log x) + w*log t)
    (x := h+w*log (1+t*x)) (by
      rw [factor_exp hw ht', factor_exp hw hx, factor_exp hw hf]
      exact le_of_eq (by ring))
  refine (tilted_collect n θ hs hL (mul_nonneg hw.le (log_nonneg ht)) hT hU).trans ?_
  refine (add_le_add (nsmul_le_nsmul_right hh n) le_rfl).trans_eq ?_
  rw [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_eq_coe, nsmul_eq_mul]
  dsimp [w]
  ring

#print axioms cut_price_collect

end ABCHeight.Tilt.Collect
