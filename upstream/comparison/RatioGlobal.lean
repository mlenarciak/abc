module

public import RatioArch
public import RatioFinite
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import Mathlib.Tactic.LinearCombination

/-! The global determinant balance over an arbitrary number field. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
    {m n : Type} [Fintype m] [Fintype n]
    {d r : ℕ} {u : ℝ} {g : Place K → ℝ}

private lemma local_log (X Y : Matrix (Fin r) (Fin r) K) (hr : 0 < r)
    (hx : X.det ≠ 0) (hy : Y.rank ≤ d) (hd : d ≤ r) (v : Place K)
    (hX : ∀ i j, v.abv (X i j) ≤ exp (Gauge.arch v u))
    (hR : ∀ i j, v.abv ((X-Y) i j) ≤ exp (g v)) (a b : ℝ) :
    log (v.abv X.det) ≤ Gauge.arch v (d*u + cost r d a b) + ((r:ℝ)-d)*g v := by
  have hd' : d ≤ Fintype.card (Fin r) := by simpa
  cases v with
  | fin z =>
    simp only [Gauge.arch_eq_zero (by simp : ¬ Gauge.IsArch (Place.fin z)),exp_zero,zero_add] at hX ⊢
    simpa only [Fintype.card_fin] using
      finite_log ((Place.fin z).isNonarchimedean (by simp)) X Y hy hd' hx hX hR
  | inf w =>
    simp only [Gauge.arch_eq (by simp : Gauge.IsArch (Place.inf w)),Place.abv_inf] at hX hR ⊢
    have hu (i j) : ‖(X.map w.embedding) i j‖ ≤ exp u := by
      rw [Matrix.map_apply,w.norm_embedding_eq]
      exact hX i j
    have he (i j) : ‖(X.map w.embedding - Y.map w.embedding) i j‖ ≤ exp (g (.inf w)) := by
      rw [Matrix.sub_apply,Matrix.map_apply,Matrix.map_apply,← map_sub,w.norm_embedding_eq]
      exact hR i j
    have hmap : (X.map w.embedding).det = w.embedding X.det := (w.embedding.map_det X).symm
    have h := arch_log (X.map w.embedding) (Y.map w.embedding) (by rwa [rank_map])
      hd' (by simpa) (by rw [hmap];exact (map_ne_zero w.embedding).mpr hx)
      hu he a b
    rw [hmap,w.norm_embedding_eq,Fintype.card_fin,add_right_comm] at h
    exact h

/-- All rank and entry bounds are placewise. An approximant at a
finite place need not have entries integral away from that place. -/
structure Data (X : Matrix m n K) (d : ℕ) (u : ℝ) (g : Place K → ℝ) : Prop where
  light : Gauge.Light g
  entries : ∀ v : Place K, ∀ i j, v.abv (X i j) ≤ exp (Gauge.arch v u)
  approx : ∀ v : Place K, ∃ Y : Matrix m n K, Y.rank ≤ d ∧
    ∀ i j, v.abv ((X-Y) i j) ≤ exp (g v)

theorem Data.balance {X : Matrix m n K} (h : Data X d u g) (hr : 0 < X.rank)
    (hd : d ≤ X.rank) (a b : ℝ) :
    0 ≤ d*u + cost X.rank d a b + ((X.rank:ℝ)-d)*Gauge.mean g := by
  obtain ⟨f,l,hx⟩ := (X.le_rank_iff_minor X.rank).mp le_rfl
  refine (Gauge.hasMean_log (P:=Place K) (X.submatrix f l).det).le
    ((Gauge.hasMean_arch _).add (h.light.hasMean.const_mul _)) ?_
  intro v
  obtain ⟨Y,hy,he⟩ := h.approx v
  exact local_log (X.submatrix f l) (Y.submatrix f l) hr hx
    ((Y.rank_submatrix_le f l).trans hy) hd v
    (fun i j => h.entries v (f i) (l j)) (fun i j => he (f i) (l j)) a b

#print axioms Data.balance
end ABCHeight.Ratio
