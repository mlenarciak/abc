module

public import PriceHeight
import Mathlib.Tactic.LinearCombination

/-!
A congruence transfer for any bounded family of matrix views.
The same prime preserves all views simultaneously. A four-site
tensor has at most seven unordered nontrivial cuts.
-/

noncomputable section
namespace ABCHeight.Minors

open Matrix Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K I m n : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype m] [Fintype n]

local notation "up" => algebraMap (𝓞 K) K


variable {J : Type} [Fintype J]

private theorem fractional_loss (q : I → ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (A : Matrix m n (𝓞 K))
    (B : I → Matrix m n (𝓞 K)) (ha : 0 < rk A)
    (hc : ∀ i j k, (q i:𝓞 K) ∣ A j k - B i j k)
    (b : ℝ) (hb : ∀ w : InfinitePlace K, ∀ j k, w (up (A j k)) ≤ exp b) :
    ∑ i, (((rk A - rk (B i) : ℕ) : ℝ) / rk A) * log (q i) ≤ b + log (rk A) := by
  have hh : 0 < (rk A : ℝ) := Nat.cast_pos.mpr ha
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,div_le_iff₀ hh,mul_comm _ (rk A:ℝ)]
  exact rank_loss q hinj hq A B ha hc b hb

private lemma log_kept {r t : ℕ} (hr : 0 < r) {δ : ℝ} (hd : δ ≤ 1/2)
    (h : ((r-t:ℕ):ℝ)/r < δ) :
    0 < t ∧ log r ≤ log t + 2*δ := by
  have hr' : 0 < (r:ℝ) := by positivity
  rw [div_lt_iff₀ hr'] at h
  have ht : (r:ℝ) - t ≤ ((r-t:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show r ≤ r-t+t by omega)
  have h₁ : (r:ℝ)/2 ≤ t := by linarith only [ht,h,mul_le_mul_of_nonneg_right hd hr'.le]
  have ht' : 0 < (t:ℝ) := by linarith only [hr',h₁]
  have hδ : 0 < δ := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) h) hr'.le
  refine ⟨Nat.cast_pos.mp ht',?_⟩
  rw [← sub_le_iff_le_add',← log_div hr'.ne' ht'.ne']
  refine (log_le_sub_one_of_pos (div_pos hr' ht')).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ ht']
  linarith only [ht,h,mul_le_mul_of_nonneg_left h₁ hδ.le]

section

variable {Row Col : J → Type} [∀ j, Fintype (Row j)] [∀ j, Fintype (Col j)]

/-- Rank transfer in all the views, with a threshold in log product. -/
public theorem simultaneous (q : I → ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (A : ∀ j, Matrix (Row j) (Col j) (𝓞 K))
    (B : I → ∀ j, Matrix (Row j) (Col j) (𝓞 K)) (ha : ∀ j, 0 < rk (A j))
    (hc : ∀ i j y x, (q i:𝓞 K) ∣ A j y x - B i j y x)
    (b : J → ℝ) (hb : ∀ j, ∀ w : InfinitePlace K, ∀ y x, w (up (A j y x)) ≤ exp (b j))
    (δ : ℝ) (hd : δ ≤ 1/2) (hm : ∑ j, (b j + log (rk (A j))) < δ * ∑ i, log (q i)) :
    ∃ i, ∀ j, 0 < rk (B i j) ∧ log (rk (A j)) ≤ log (rk (B i j)) + 2*δ := by
  let d (j : J) (i : I) := ((rk (A j) - rk (B i j) : ℕ) : ℝ) / rk (A j)
  have hh : ∑ j, ∑ i, d j i * log (q i) ≤ ∑ j, (b j + log (rk (A j))) :=
    sum_le_sum fun j _ => fractional_loss q hinj hq (A j) (fun i => B i j) (ha j)
      (fun i => hc i j) (b j) (hb j)
  rw [sum_comm] at hh
  have hi : ∃ i, ∀ j, d j i < δ := by
    by_contra! h
    apply (hh.trans_lt hm).not_ge
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨j,hj⟩ := h i
    have hl := log_natCast_nonneg (q i)
    refine le_trans (mul_le_mul_of_nonneg_right hj hl) ?_
    refine single_le_sum (f:=fun a => d a i * log (q i)) ?_ (mem_univ j)
    exact fun k _ => mul_nonneg (by unfold d; positivity) hl
  obtain ⟨i,hi⟩ := hi
  exact ⟨i, fun j => log_kept (ha j) hd (hi j)⟩

/-- A direct substitute for the many-prime transfer on all nonnegative
linear combinations of at most seven log ranks at the effective scales.
Only entries of the target itself require a size bound. -/
public theorem four_sites (q : I → ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (A : ∀ j, Matrix (Row j) (Col j) (𝓞 K))
    (B : I → ∀ j, Matrix (Row j) (Col j) (𝓞 K)) (ha : ∀ j, 0 < rk (A j))
    (hc : ∀ i j y x, (q i:𝓞 K) ∣ A j y x - B i j y x)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hJ : Fintype.card J ≤ 7)
    (b c : ℝ) (hpos : 0 < b) (hpos' : 0 < c) (hsmall : c ≤ 1)
    (hb : ∀ j, ∀ v : InfinitePlace K, ∀ y x, v (up (A j y x)) ≤ exp (4*b))
    (hr : ∀ j, log (rk (A j)) ≤ b/8)
    (hm : (1 + ((∑ j, w j) + 1) * 300 / c) * (10*b) ≤ Fintype.card I) :
    ∃ i, (∀ j, 0 < rk (B i j)) ∧
      (∑ j, w j * log (rk (A j))) ≤ (∑ j, w j * log (rk (B i j))) + c := by
  let W := ∑ j, w j
  have hw₀ : 0 ≤ W := sum_nonneg fun j _ => hw j
  let δ := c/(2*(W+1))
  have hd : δ ≤ 1/2 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : ∑ j, (4*b+log (rk (A j))) < δ * ∑ i, log (q i) := by
    have h₁ : ∑ j, (4*b+log (rk (A j))) ≤ 35*b := by
      calc
        _ ≤ ∑ _j : J, 5*b := sum_le_sum fun j _ => by linarith only [hr j,hpos]
        _ ≤ _ := by
          rw [sum_const,card_univ,nsmul_eq_mul]
          have hJ' : (Fintype.card J:ℝ) ≤ 7 := by exact_mod_cast hJ
          linarith only [mul_le_mul_of_nonneg_right hJ' hpos.le]
    have h₂ : (Fintype.card I:ℝ)/2 ≤ ∑ i, log (q i) := by
      have hh : (1:ℝ)/2 ≤ log 2 := by
        linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
      convert sum_le_sum (s:=univ) (fun i _ => hh.trans (log_le_log (by norm_num)
        (show (2:ℝ) ≤ q i by exact_mod_cast (hq i).two_le))) using 1
      rw [sum_const,card_univ,nsmul_eq_mul]
      ring
    change (1+(W+1)*300/c)*(10*b) ≤ _ at hm
    have hh : δ*((W+1)*300/c)=150 := by unfold δ; field_simp; ring
    have hb' := congrArg (fun x : ℝ => b*x) hh
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hδ.le,mul_le_mul_of_nonneg_left hm hδ.le,
      hb',hpos,mul_pos hδ hpos]
  obtain ⟨i,hi⟩ := simultaneous q hinj hq A B ha hc (fun _ => 4*b) hb δ hd hs
  refine ⟨i,fun j => (hi j).1,?_⟩
  have hh := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (hi j).2 (hw j)
  simp only [mul_add,sum_add_distrib,← sum_mul] at hh
  have hfee : W * (2*δ) ≤ c := by
    unfold δ
    field_simp
    linarith only [hpos']
  exact hh.trans (add_le_add le_rfl hfee)

end
#print axioms four_sites
end ABCHeight.Minors
