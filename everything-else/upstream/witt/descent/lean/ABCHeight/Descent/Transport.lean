import ABCHeight.Descent.Window
import ABCHeight.Descent.Survivors

/-!
# Propagation across extraction and exact division
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F] [IsDomain F]
  {w : σ → ℕ} {P : ZP σ F} {μ b n : ℕ} {Q : Polynomial (MP σ F[X])}

lemma transport (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    {c : F} {a v B D : ℝ} {W : σ → ℝ}
    (ht : Cap (charge B W) D (translate w c P))
    (hw : ∀ i, a + w i * v ≤ W i) :
    Cap (charge B W) (D - μ*a - b*v - n*B) (translate w c (unpack (Q.coeff 0))) := by
  intro d hd
  rw [← Finsupp.optionElim_some d] at hd ⊢
  rw [MvPolynomial.mem_support_iff] at hd
  have hh := shifted_least h c d.some (d none)
  have he := ne_of_eq_of_ne hh (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd)
  have hu := layer_cost w μ ht (fun _ _ i _ => hw i) he
  rw [weight_option]
  push_cast at hu
  linarith

lemma transport_raw (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    {a v B D : ℝ} {W : σ → ℝ}
    (ht : Cap (charge B W) D P) (hw : ∀ i, a + w i * v ≤ W i) :
    Cap (charge B W) (D - μ*a - b*v - n*B) (unpack (Q.coeff 0)) := by
  have he := transport h (c:=0) (by rwa [translate_zero] : Cap (charge B W) D (translate w 0 P)) hw
  rwa [translate_zero] at he

lemma transport_energy (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    {L : ℝ} (ht : Energy w L P) :
    Energy w (L - b - n) (unpack (Q.coeff 0)) :=
  (transport_raw h ht (a:=0) (v:=-1) (fun _ => by simp)).mono (by linarith)

lemma transport_range (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    {r : ℕ} (ht : InRange w ((r:ℝ)+2) P) :
    InRange w ((r:ℝ)+2) (unpack (Q.coeff 0)) := by
  rw [range_iff] at ht ⊢
  exact (transport_raw h ht (a:=0) (v:=0) (fun i => by simpa using outside_nonneg w r i)).mono
    (by simp)

lemma transport_mass (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    (h0 : Q.coeff 0 ≠ 0) : (Q.coeff 0).totalDegree + μ ≤ mass P := by
  obtain ⟨e,he,hdeg⟩ := mass_witness h0
  have he' : e ∈ (eval (MvPolynomial.C (0:F[X])) Q).support := by
    rwa [map_zero,← coeff_zero_eq_eval_zero]
  rw [← hdeg]
  exact below_peak h he'

lemma transport_strong (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    (ht : Strong (mass P) P) (h0 : Q.coeff 0 ≠ 0) :
    Strong (Q.coeff 0).totalDegree (unpack (Q.coeff 0)) := by
  have hq := transport_mass h h0
  intro d
  rw [pack_unpack]
  have he := factor_dvd h (strong_layer w (μ:=μ) ht d) 0
  exact dvd_trans (pow_dvd_pow _ (by omega)) he

lemma transport_tag (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    {D S : ℝ} {c : F} (ht : Tag (mass P) (D-S) (translate w c P))
    (h0 : Q.coeff 0 ≠ 0) :
    Tag (Q.coeff 0).totalDegree (D-(S+n)) (translate w c (unpack (Q.coeff 0))) := by
  have hq : ((Q.coeff 0).totalDegree:ℝ)+μ ≤ mass P := by exact_mod_cast transport_mass h h0
  rw [tag_iff] at ht ⊢
  exact (transport h ht (a:=-2) (v:=0) (fun _ => by simp)).mono (by linarith)

end ABCHeight.Descent.Tangent
