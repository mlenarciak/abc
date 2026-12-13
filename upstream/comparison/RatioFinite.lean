module

public import PriceMinors
import all PriceMinors
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-! Any nonarchimedean place gives the full power of the local saving. -/
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset ABCHeight.Minors

variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    {v : AbsoluteValue K ℝ}

private lemma det_rows (hv : IsNonarchimedean v) (A : Matrix n n K)
    (b : n → ℝ) (h : ∀ i j, v (A i j) ≤ b i) :
    v A.det ≤ ∏ i, b i := by
  rw [← det_transpose,det_apply]
  obtain ⟨σ,_,hs⟩ := hv.finset_image_add_of_nonempty
    (g:=fun σ : Equiv.Perm n => Equiv.Perm.sign σ • ∏ i, Aᵀ (σ i) i) univ_nonempty
  refine hs.trans ?_
  have hp : v (∏ i, A i (σ i)) ≤ ∏ i, b i := by
    rw [map_prod]
    exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => h i _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ht|ht <;> simpa [ht] using hp

public lemma finite_log (hv : IsNonarchimedean v) (X Y : Matrix n n K)
    {d : ℕ} (hy : Y.rank ≤ d) (hd : d ≤ Fintype.card n)
    (hx : X.det ≠ 0) {e : ℝ} (hX : ∀ i j, v (X i j) ≤ 1)
    (hR : ∀ i j, v ((X-Y) i j) ≤ exp e) :
    log (v X.det) ≤ ((Fintype.card n:ℝ)-d)*e := by
  rw [log_le_iff_le_exp (v.pos hx)]
  rcases le_total 0 e with he|he
  · have hh := det_rows hv X (fun _ => 1) hX
    rw [prod_const_one] at hh
    exact hh.trans (one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hd)) he))
  have hY (i j) : v (Y i j) ≤ 1 := by
    have hu := hv (X i j) (-((X-Y) i j))
    rw [v.map_neg,Matrix.sub_apply,neg_sub,add_sub_cancel] at hu
    exact hu.trans (max_le (hX i j) ((hR i j).trans (exp_le_one_iff.mpr he)))
  have heq : X.det = ∑ s : Finset n, (blend s Y (X-Y)).det := by
    rw [← det_expand,add_sub_cancel]
  rw [heq]
  obtain ⟨S,_,hs⟩ := hv.finset_image_add_of_nonempty
    (g:=fun s => (blend s Y (X-Y)).det) univ_nonempty
  refine hs.trans ?_
  by_cases hn : (blend S Y (X-Y)).det = 0
  · rw [hn,map_zero]; exact (exp_pos _).le
  have hc : S.card ≤ d := by
    have hh := pivots (RingHom.id K) (fun _ _ h => h) S Y (X-Y) hn
    simpa using hh.trans hy
  let b (i : n) := if i ∈ S then (1:ℝ) else exp e
  have hb (i j) : v (blend S Y (X-Y) i j) ≤ b i := by
    by_cases hi : i ∈ S
    · simpa [blend,b,Finset.piecewise,hi] using hY i j
    · simpa [blend,b,Finset.piecewise,hi] using hR i j
  refine (det_rows hv _ b hb).trans ?_
  rw [← prod_mul_prod_compl S]
  have h₁ : ∏ i ∈ S, b i = 1 := prod_eq_one fun _ hi => ite_eq_left hi
  have h₂ : ∏ i ∈ Sᶜ, b i = (exp e)^Sᶜ.card := by
    rw [← prod_const]
    exact prod_congr rfl fun _ hi => ite_eq_right (mem_compl.mp hi)
  rw [h₁,h₂,one_mul,← exp_nat_mul,card_compl,Nat.cast_sub (card_le_univ _),exp_le_exp]
  exact mul_le_mul_of_nonpos_right (sub_le_sub_left (Nat.cast_le.mpr hc) _) he

#print axioms finite_log
end ABCHeight.Ratio
