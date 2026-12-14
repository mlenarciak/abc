import ABCHeight.Descent.Survivors
import ABCHeight.Descent.WeightedPeak

/-!
# Single-stage diagonal descent

A label mixture is built from distributions whose largest atom
is at the origin, the transverse endpoint at 1, and interpolation.
This includes each point of the polygonal charge in the manuscript.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

universe u v

variable {F : Type u} {σ : Type v} [Field F]

inductive LabelMixture (s : Finset F) (D : F → ℝ) : ℝ → ℝ → ℝ → Prop
  | labels (W : F → ℝ) (h : ∀ c ∈ s, 0 ≤ W c ∧ W c ≤ W 0)
      (hm : ∑ c ∈ s, W c = 1) :
      LabelMixture s D (W 0) (∑ c ∈ s, W c * D c) 1
  | transverse : LabelMixture s D 1 0 0
  | mix {p₁ Z₁ w₁ p₂ Z₂ w₂ : ℝ}
      (h₁ : LabelMixture s D p₁ Z₁ w₁) (h₂ : LabelMixture s D p₂ Z₂ w₂)
      {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      LabelMixture s D (t*p₁+(1-t)*p₂) (t*Z₁+(1-t)*Z₂) (t*w₁+(1-t)*w₂)

lemma LabelMixture.unit {s : Finset F} {D : F → ℝ} {p Z v : ℝ}
    (h : LabelMixture s D p Z v) : 0 ≤ v ∧ v ≤ 1 := by
  induction h with
  | labels => exact ⟨zero_le_one,le_rfl⟩
  | transverse => exact ⟨le_rfl,zero_le_one⟩
  | @mix _ _ v₁ _ _ v₂ _ _ t ht ht' ih₁ ih₂ =>
    have hn := sub_nonneg.mpr ht'
    exact ⟨add_nonneg (mul_nonneg ht ih₁.1) (mul_nonneg hn ih₂.1), by
      linarith only [mul_le_mul_of_nonneg_left ih₁.2 ht, mul_le_mul_of_nonneg_left ih₂.2 hn]⟩

theorem single_stage {w : σ → ℕ} (hw : Function.Injective w)
    {P : ZP σ F} {r b n : ℕ} {Q : Polynomial (MP σ F[X])}
    (h : family (peak w (pack P)) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    (h0 : Q.coeff 0 ≠ 0) (hne : eval (MvPolynomial.C X) Q ≠ 0)
    (hs : Strong (mass P) P) (hr : InRange w ((r:ℝ)+2) P)
    {s : Finset F} {D : F → ℝ} {S p Z v : ℝ}
    (hz : 0 ∈ s)
    (ht : ∀ c ∈ s, Tag (mass P) (D c - S) (translate w c P))
    (hf : ∀ c ∈ s, InRange w ((r:ℝ)+2) (translate w c P))
    (hm : LabelMixture s D p Z v) :
    (b:ℝ) + n + 2*(Q.coeff 0).totalDegree ≤
      Z - v*S + (((r:ℝ)+2)*p-2)*width w P + ((r:ℝ)+2)*(1-p)*n := by
  classical
  induction hm with
  | labels W hW hm =>
    obtain ⟨d,l,hd,hq,hl⟩ := diagonal_survivor hw h hne hs
    have hu := weighted_peak w s W D (by positivity : 0 ≤ (r:ℝ)+2) (hW 0 hz).1 hz rfl
      hW hm hf ht hd
    obtain ⟨e,he,hdeg⟩ := mass_witness h0
    have he' : e ∈ (eval (MvPolynomial.C (0:F[X])) Q).support := by
      rwa [map_zero,← coeff_zero_eq_eval_zero]
    have he0 := below_peak (P:=P) (μ:=width w P) h he'
    rw [hdeg] at he0
    have hq' : (d.degree:ℝ)+width w P ≤ mass P := by exact_mod_cast hq
    have hl' : (b:ℝ)+2*(Q.coeff 0).totalDegree ≤ l := by
      exact_mod_cast (show b+2*(Q.coeff 0).totalDegree ≤ l by omega)
    linarith only [hu,hq',hl']
  | transverse =>
    have hl : (b:ℝ)+n+2*(Q.coeff 0).totalDegree ≤ (r:ℝ)*width w P := by
      exact_mod_cast transverse_limit hw h h0 hr
    linarith only [hl]
  | mix _ _ ht0 ht1 ih₁ ih₂ =>
    linarith only [mul_le_mul_of_nonneg_left ih₁ ht0,
      mul_le_mul_of_nonneg_left ih₂ (sub_nonneg.mpr ht1)]

end ABCHeight.Descent.Tangent
