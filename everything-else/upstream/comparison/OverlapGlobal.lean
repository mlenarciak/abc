module

public import OverlapArch
import Mathlib.Tactic.LinearCombination

/-! A finite place carries the full slope of its error saving. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio.Overlap

open Real Matrix Finset NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
    {m n : Type} [Fintype m] [Fintype n]
    {d r : ℕ} {u t A B : ℝ} {g : Place K → ℝ}

private lemma local_log (X Y : Matrix (Fin r) (Fin r) K)
    (hx : X.det ≠ 0) (hy : Y.rank ≤ d) (hd : d < r) (v : Place K)
    (hX : ∀ i j, v.abv (X i j) ≤ exp (Gauge.arch v u))
    (hR : ∀ i j, v.abv ((X-Y) i j) ≤ exp (g v)) (h : Budget r d u t A B) :
    log (v.abv X.det) ≤ Gauge.arch v (intercept r d u t A B) + B*g v := by
  have hd' : d < Fintype.card (Fin r) := by simpa
  cases v with
  | fin z =>
    simp only [Gauge.arch_eq_zero (by simp : ¬ Gauge.IsArch (Place.fin z)),exp_zero,zero_add] at hX ⊢
    have hu := (Place.fin z).isNonarchimedean (by simp)
    rcases le_total (g (.fin z)) 0 with hg|hg
    · have h₁ := finite_log hu X Y hy hd'.le hx hX hR
      rw [Fintype.card_fin] at h₁
      exact h₁.trans (mul_le_mul_of_nonpos_right h.cap hg)
    · have h₀ : (0 : Matrix (Fin r) (Fin r) K).rank ≤ d := by simp
      have h₁ := finite_log hu X 0 h₀ hd'.le hx (e:=0) hX
        (by simpa only [sub_zero,exp_zero] using hX)
      rw [mul_zero] at h₁
      exact h₁.trans (mul_nonneg h.nonneg hg)
  | inf w =>
    simp only [Gauge.arch_eq (by simp : Gauge.IsArch (Place.inf w)),Place.abv_inf] at hX hR ⊢
    have hu (i j) : ‖(X.map w.embedding) i j‖ ≤ exp u := by
      rw [Matrix.map_apply,w.norm_embedding_eq]
      exact hX i j
    have he (i j) : ‖(X.map w.embedding - Y.map w.embedding) i j‖ ≤ exp (g (.inf w)) := by
      rw [Matrix.sub_apply,Matrix.map_apply,Matrix.map_apply,← map_sub,w.norm_embedding_eq]
      exact hR i j
    have hmap : (X.map w.embedding).det = w.embedding X.det := (w.embedding.map_det X).symm
    have hbudget : Budget (Fintype.card (Fin r)) d u t A B := by simpa
    have hl := arch (X.map w.embedding) (Y.map w.embedding) (by rwa [rank_map])
      hd' (by rw [hmap];exact (map_ne_zero w.embedding).mpr hx)
      hu he hbudget
    rw [hmap,w.norm_embedding_eq,Fintype.card_fin] at hl
    exact hl

theorem balance {X : Matrix m n K} (h : Data X d u g)
    (hd : d < X.rank) (hb : Budget X.rank d u t A B) :
    0 ≤ intercept X.rank d u t A B + B*Gauge.mean g := by
  obtain ⟨f,l,hx⟩ := (X.le_rank_iff_minor X.rank).mp le_rfl
  refine (Gauge.hasMean_log (P:=Place K) (X.submatrix f l).det).le
    ((Gauge.hasMean_arch _).add (h.light.hasMean.const_mul _)) ?_
  intro v
  obtain ⟨Y,hy,he⟩ := h.approx v
  exact local_log (X.submatrix f l) (Y.submatrix f l) hx
    ((Y.rank_submatrix_le f l).trans hy) hd v
    (fun i j => h.entries v (f i) (l j)) (fun i j => he (f i) (l j)) hb

#print axioms balance
end ABCHeight.Ratio.Overlap
