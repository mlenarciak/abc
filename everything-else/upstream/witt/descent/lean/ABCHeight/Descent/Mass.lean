import ABCHeight.Descent.FlatCap
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Ordinary degree, extra divisibility and residual weight
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F]

def mass (P : ZP σ F) : ℕ := (pack P).totalDegree

def Strong (M : ℕ) (P : ZP σ F) : Prop :=
  ∀ d : σ →₀ ℕ, X^(2*(M-d.degree)) ∣ (pack P).coeff d

def Energy (w : σ → ℕ) (L : ℝ) (P : ZP σ F) : Prop :=
  Cap (charge (-1) (fun i => -(w i : ℝ))) (-L) P

lemma mass_witness {K : Type*} [CommRing K] {A : MP σ K} (ha : A ≠ 0) :
    ∃ d ∈ A.support, d.degree = A.totalDegree := by
  obtain ⟨d,hd,hq⟩ := Finset.exists_mem_eq_sup A.support
    (MvPolynomial.support_nonempty.mpr ha) (fun e : σ →₀ ℕ => e.degree)
  exact ⟨d,hd,hq.symm⟩

lemma pack_ne {P : ZP σ F} (h : P ≠ 0) : pack P ≠ 0 := by
  intro hz
  exact h ((unpack_pack P).symm.trans (by rw [hz,map_zero]))

lemma mass_cap (P : ZP σ F) :
    Cap (charge 0 (fun _ => 1)) (mass P) P := by
  intro d hd
  rw [← Finsupp.optionElim_some d] at hd ⊢
  rw [weight_option,weight_uniform,mul_one,mul_zero,zero_add]
  rw [MvPolynomial.mem_support_iff,← pack_coeff] at hd
  have hn : d.some ∈ (pack P).support := by
    exact MvPolynomial.mem_support_iff.mpr (fun he => hd (by rw [he,coeff_zero]))
  have h : d.some.degree ≤ mass P := MvPolynomial.le_totalDegree hn
  exact_mod_cast h

lemma Strong.cap {M : ℕ} {P : ZP σ F} (h : Strong M P) :
    Cap (charge (-1) (fun _ => -2)) (-2*M) P := by
  intro d hd
  rw [← Finsupp.optionElim_some d] at hd ⊢
  rw [weight_option,weight_uniform]
  rw [MvPolynomial.mem_support_iff,← pack_coeff] at hd
  have he : 2*(M-d.some.degree) ≤ d none :=
    le_of_not_gt (fun hl => hd (X_pow_dvd_iff.mp (h _) _ hl))
  have hh : 2*M ≤ d none + 2*d.some.degree := by omega
  have hr : 2*(M : ℝ) ≤ d none + 2*(d.some.degree : ℝ) := by exact_mod_cast hh
  linarith

variable [Nontrivial F]

lemma degree_layer (w : σ → ℕ) {μ : ℕ} {P : ZP σ F}
    {d : σ →₀ ℕ} {l j : ℕ}
    (hn : (((family (layer w μ P)).coeff j).coeff d).coeff l ≠ 0) :
    d.degree + μ ≤ mass P := by
  have h := layer_cost w μ (v:=0) (a:=1) (mass_cap P) (fun _ _ _ _ => by simp) hn
  rw [weight_uniform] at h
  have hh : (d.degree : ℝ) + μ ≤ mass P := by linarith
  exact_mod_cast hh

lemma strong_layer (w : σ → ℕ) {μ : ℕ} {P : ZP σ F}
    {M : ℕ} (h : Strong M P) (d : σ →₀ ℕ) (j : ℕ) :
    X^(2*(M-μ-d.degree)) ∣ ((family (layer w μ P)).coeff j).coeff d := by
  rw [X_pow_dvd_iff]
  intro l hl
  by_contra hn
  have ht := layer_cost w μ (v:=0) (a:=-2) h.cap (fun _ _ _ _ => by simp) hn
  rw [weight_uniform] at ht
  have hh : 2*(M : ℝ) ≤ l + 2*μ + 2*d.degree := by linarith
  have hz : 2*M ≤ l + 2*μ + 2*d.degree := by exact_mod_cast hh
  omega

lemma z_layer (w : σ → ℕ) {r μ : ℕ} {P : ZP σ F}
    (h : InRange w ((r:ℝ)+2) P) {d : σ →₀ ℕ} {l j : ℕ}
    (hn : (((family (layer w μ P)).coeff j).coeff d).coeff l ≠ 0) :
    j ≤ r*μ := by
  have hc : Cap (charge 0 (fun _ => 0)) 0 P := by
    intro m _
    rw [← Finsupp.optionElim_some m,weight_option,weight_uniform]
    simp
  have hh : ∀ d ∈ P.support, ∀ i, some i ∈ d.support → -(r:ℝ)+w i*1 ≤ 0 := by
    intro e he i hi
    have hu : (w i:ℝ)+2 ≤ (r:ℝ)+2 := h e he _ hi
    linarith
  have ht := layer_cost w μ hc hh hn
  rw [weight_uniform] at ht
  have hj : (j:ℝ) ≤ (r:ℝ)*μ := by linarith
  exact_mod_cast hj

end ABCHeight.Descent.Tangent
