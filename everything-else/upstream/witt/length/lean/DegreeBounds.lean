import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tracking the two errors in the exponential length comparison

These are consequences of explicit degree inequalities. The construction
of the sequence from Witt sections is in the companion paper.
-/

open Finset Real

namespace ABCHeight.Length

/-- Last index `n` means length `n+1`. We write the degree sequence in units
of its last term, so that the last term is one. The entries after it
are unrestricted. -/
structure Initial (d : ℕ → ℝ) (n : ℕ) (v a : ℝ) : Prop where
  last : d n = 1
  pos : 0 < n
  v_nonneg : 0 ≤ v
  nonneg : 0 ≤ d 0
  next : 0 ≤ d 1
  base : d 0 ≤ 3 * v
  pair : d 0 + d 1 ≤ a * v
  two : ∀ i : ℕ, i + 2 ≤ n →
    ((i : ℝ) + 1) * d (i + 2) ≤ d (i + 1) + ((i : ℝ) + 2) * d i

/-- The sum up to, but excluding, index `j`. -/
def partialSum (d : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, d i

theorem partialSum_succ (d : ℕ → ℝ) (j : ℕ) : partialSum d (j+1) = partialSum d j + d j :=
  sum_range_succ d j

variable {d : ℕ → ℝ} {n : ℕ} {v a : ℝ}

/-- The two alternating affine upper bounds solve the two-step recurrence
with equality. -/
theorem Initial.alternating (h : Initial d n v a) (i : ℕ) :
    (2*i ≤ n → d (2*i) ≤ d 0 + (i : ℝ) * (d 0 + d 1)) ∧
    (2*i+1 ≤ n → d (2*i+1) ≤ d 1 + (i : ℝ) * (d 0 + d 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, Nat.cast_succ]
    have even : 2*i+2 ≤ n →
        d (2*i+2) ≤ d 0 + ((i : ℝ)+1) * (d 0+d 1) := by
      intro hi
      have hstep := h.two (2*i) hi
      push_cast at hstep
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*i+1 by positivity)
      linarith only [hstep, ih.2 (by omega),
        mul_le_mul_of_nonneg_left (ih.1 (by omega)) (show (0:ℝ) ≤ 2*i+2 by positivity)]
    refine ⟨even, ?_⟩
    intro hi
    have hstep := h.two (2*i+1) (by omega)
    rw [show 2*i+1+2 = 2*i+2+1 by omega, show 2*i+1+1 = 2*i+2 by omega] at hstep
    push_cast at hstep
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*i+2 by positivity)
    linarith only [hstep, even (by omega),
      mul_le_mul_of_nonneg_left (ih.2 (by omega)) (show (0:ℝ) ≤ 2*i+3 by positivity)]

/-- A bound for the terminal index that does not require the energy step. -/
theorem Initial.short (h : Initial d n v a) (i : ℕ) (hi : n ≤ 2*i+1) :
    1 ≤ ((i:ℝ)+1)*(a*v) := by
  let k := n/2
  have hk : k ≤ i := by unfold k; omega
  have aux : ((k:ℝ)+1)*(d 0 + d 1) ≤ ((i:ℝ)+1)*(a*v) :=
    mul_le_mul (by exact_mod_cast Nat.add_le_add_right hk 1) h.pair
      (add_nonneg h.nonneg h.next) (by positivity)
  have he := h.alternating k
  rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with hn|hn
  · have u := he.1 (by omega)
    rw [← hn,h.last] at u
    linarith only [u,aux,h.next]
  · have u := he.2 (by omega)
    rw [← hn,h.last] at u
    linarith only [u,aux,h.nonneg]

theorem Initial.evenSum (h : Initial d n v a) (i : ℕ) (hi : 2*i ≤ n+1) :
    partialSum d (2*i) ≤ (i : ℝ)^2 * (d 0 + d 1) := by
  induction i with
  | zero => simp [partialSum]
  | succ i ih =>
    rw [Nat.mul_succ, Nat.cast_succ, partialSum_succ _ (_+1), partialSum_succ]
    have he := h.alternating i
    linarith only [ih (by omega), he.1 (by omega), he.2 (by omega)]

/-- Local estimates from the two charts, the third mark and the reciprocal
substitution. Here `v` is the error in the first weight, `u` the error in
the square test and `r` the additional loss in small characteristic. -/
def Energy (d : ℕ → ℝ) (n : ℕ) (v u r : ℝ) : Prop :=
  ∀ j : ℕ, 4 ≤ j → j ≤ n →
    ∃ m N : ℝ, d j - 3*v ≤ 2*m ∧ (j:ℝ) * d j ≤ partialSum d j + 2*N ∧
      2*N ≤ 6*m + 2*((j:ℝ)-3)*(2*d j + u - 4*m + r)

variable {u r c : ℝ}

noncomputable def allowance (d : ℕ → ℝ) (v : ℝ) (j : ℕ) : ℝ :=
  (partialSum d j - 9*v) / ((j : ℝ) - 3)

theorem Energy.step (e : Energy d n v u r) (hc : 12*v+2*u+2*r ≤ c)
    {j : ℕ} (hj : 4 ≤ j) (hn : j ≤ n) :
    d j ≤ allowance d v j + c := by
  obtain ⟨m, N, hm, hl, hu⟩ := e j hj hn
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  rw [← sub_le_iff_le_add, allowance, le_div_iff₀ (by linarith : 0 < (j:ℝ)-3)]
  linarith only [hl, hu,
    mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4*((j:ℝ)-3)-3 by linarith),
    mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (j:ℝ)-3 by linarith)]


private lemma update {S D x : ℝ} (hx : 0 < x) (h : D ≤ S/x + c) :
    (S+D)/(x+1) ≤ S/x + c/(x+1) := by
  have hx' : 0 < x+1 := by linarith
  rw [div_le_iff₀ hx', add_mul, div_mul_cancel₀ _ hx'.ne', mul_add,
    div_mul_cancel₀ _ hx.ne', mul_one]
  linarith

private lemma logCost {x : ℝ} (hx : 0 < x) : 1/(x+1) ≤ log (x+1) - log x := by
  have hx' : 0 < x+1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hx hx')
  rw [log_div hx.ne' hx'.ne'] at hl
  have aux : x/(x+1) + 1/(x+1) = 1 := by
    rw [← add_div, div_self hx'.ne']
  linarith

theorem Energy.next (e : Energy d n v u r) (hc : 12*v+2*u+2*r ≤ c)
    {j : ℕ} (hj : 4 ≤ j) (hn : j ≤ n) :
    allowance d v (j+1) ≤ allowance d v j + c / ((j : ℝ)-3+1) := by
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  have hs := update (show (0:ℝ) < (j:ℝ)-3 by linarith) (e.step hc hj hn)
  unfold allowance
  rw [partialSum_succ, Nat.cast_succ, show (j:ℝ)+1-3 = (j:ℝ)-3+1 by ring,
    show partialSum d j + d j - 9*v = partialSum d j - 9*v + d j by ring]
  exact hs


theorem Energy.iterate (e : Energy d n v u r) (hc : 12*v+2*u+2*r ≤ c)
    (pc : 0 ≤ c) {b : ℕ} (hb : 4 ≤ b) (hbn : b ≤ n) :
    d n ≤ allowance d v b + c * (1 + log ((n : ℝ)-3) - log ((b : ℝ)-3)) := by
  have hh : ∀ i : ℕ, b ≤ i → i ≤ n →
      allowance d v i ≤ allowance d v b + c * (log ((i:ℝ)-3) - log ((b:ℝ)-3)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hbi ih =>
      intro hin
      have hi' : 4 ≤ i := hb.trans hbi
      have hi'' : (4:ℝ) ≤ i := by exact_mod_cast hi'
      have hl := mul_le_mul_of_nonneg_left
        (logCost (show (0:ℝ) < i-3 by linarith)) pc
      rw [← mul_div_assoc, mul_one] at hl
      rw [Nat.cast_succ, show (i:ℝ)+1-3 = (i:ℝ)-3+1 by ring]
      linarith only [e.next hc hi' (by omega), ih (by omega), hl]
  linarith only [e.step hc (hb.trans hbn) le_rfl, hh n hbn le_rfl]


/-- Start at any even index for which the displayed inequality is available.
The factor `g` survives before the exponential. -/
theorem exponential (h : Initial d n v a) (e : Energy d n v u r)
    (hc : 12*v+2*u+2*r ≤ c) (pc : 0 < c)
    {i : ℕ} (hi : 4 ≤ 2*i) (hn : 2*i ≤ n)
    {g : ℝ} (hg : 0 < g)
    (pay : (((i:ℝ)^2 * a - 9)*v) / (2*i-3) + c ≤ c * log ((2*i-3)/g)) :
    g * exp (1/c) ≤ (n:ℝ) - 3 := by
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hi.trans hn
  have hi4 : (4:ℝ) ≤ 2*i := by exact_mod_cast hi
  have Hb : 0 < 2*(i:ℝ)-3 := by linarith
  have Hn : 0 < (n:ℝ)-3 := by linarith
  have hs := h.evenSum i (by omega)
  have he := e.iterate hc pc.le hi hn
  rw [h.last, allowance] at he
  push_cast at he
  have hsa : (partialSum d (2*i)-9*v) / (2*(i:ℝ)-3) ≤
      (((i:ℝ)^2*a-9)*v)/(2*i-3) := by
    apply div_le_div_of_nonneg_right _ Hb.le
    linarith only [hs,mul_le_mul_of_nonneg_left h.pair (sq_nonneg (i:ℝ))]
  rw [log_div Hb.ne' hg.ne'] at pay
  rw [mul_comm, ← le_div_iff₀ hg, ← Real.le_log_iff_exp_le (div_pos Hn hg),
    log_div Hn.ne' hg.ne', div_le_iff₀ pc]
  linarith only [he,hsa,pay]


private lemma log_small {x : ℝ} (hx : 0 < x) :
    (34849:ℝ)/10000 - 12/x ≤ log x := by
  have ht := log_le_sub_one_of_pos (div_pos (show (0:ℝ)<12 by norm_num) hx)
  rw [log_div (by norm_num) hx.ne', show (12:ℝ)=2*2*3 by norm_num,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)] at ht
  linarith only [ht, log_two_gt_d9, log_three_gt_d9]

private lemma log_fourteen : (13:ℝ)/5 ≤ log 14 := by
  have ht := log_le_sub_one_of_pos (show (0:ℝ)<16/14 by norm_num)
  rw [log_div (by norm_num) (by norm_num), show (16:ℝ)=2^4 by norm_num, log_pow] at ht
  norm_num at ht
  linarith only [ht, log_two_gt_d9]


/-- The factor 6p/(p-1) is at most 9 in odd characteristic.
When p is at least the length, the last index also controls it. -/
theorem first_factors {p : ℝ} (hp : 3 ≤ p) :
    6*p/(p-1) ≤ 9 ∧
    ((n:ℝ)+1 ≤ p → (n:ℝ)*(6*p/(p-1)-6) ≤ 6) := by
  have hp' : 0 < p-1 := by linarith
  constructor
  · rw [div_le_iff₀ hp']
    linarith
  intro hn
  rw [mul_sub, ← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ hp']
  linarith

private lemma first_le {i : ℕ} (hi : 0 < i) (hin : i ≤ n)
    (ha : (n:ℝ)*(a-6) ≤ 6) :
    (i:ℝ)*(a-6) ≤ 6 := by
  by_cases h : 0 ≤ a-6
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hin : (i:ℝ) ≤ n) h).trans ha
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge h)) (by norm_num)


variable {ε : ℝ}

/-- Length obstruction with the first and square tolerances at a prescribed
point, assuming the two local energy inequalities in the large-prime range. -/
theorem prescribed (he : 0 < ε) (hs : ε < 1/100)
    (h : Initial d n (2*ε) a) (ha : a ≤ 9) (hp : (n:ℝ)*(a-6) ≤ 6)
    (e : Energy d n (2*ε) (8*ε) 0) :
    4 + exp (1 / (40*ε)) ≤ (n:ℝ)+1 := by
  have hn : 10 ≤ n := by
    by_contra! hsmall
    have hu := h.short 4 (by omega)
    norm_num at hu
    linarith only [hu, hs, mul_le_mul_of_nonneg_right ha he.le]
  have h10 := first_le (by decide : 0 < 10) hn hp
  norm_num at h10
  have hn' : 14 ≤ n := by
    by_contra! hsmall
    have hu := h.short 6 (by omega)
    norm_num at hu
    have ha' : a ≤ 33/5 := by linarith only [h10]
    linarith only [hu, hs, mul_le_mul_of_nonneg_right ha' he.le]
  have h14 := first_le (by decide : 0 < 14) hn' hp
  norm_num at h14
  have ha' : a ≤ 45/7 := by linarith only [h14]
  have ht := exponential (c := 40*ε) (i := 7) h e (by linarith) (by positivity)
    (by decide) hn' (show (0:ℝ) < 1 by norm_num) (by
      norm_num
      have hl := log_small (show (0:ℝ)<11 by norm_num)
      linarith only [mul_le_mul_of_nonneg_right ha' he.le,
        mul_le_mul_of_nonneg_right hl he.le, he])
  linarith only [ht]


/-- Length obstruction with the stronger tolerances in the count of
vanishing conditions, if imposed in the three systems at once. -/
theorem counted (he : 0 < ε) (hs : ε < 1/100)
    (h : Initial d n (ε/2) a) (ha : a ≤ 9) (hp : (n:ℝ)*(a-6) ≤ 6)
    (e : Energy d n (ε/2) (4*ε) 0) :
    4 + 5/3 * exp (1 / (14*ε)) ≤ (n:ℝ)+1 := by
  have hn : 20 ≤ n := by
    by_contra! hsmall
    have hu := h.short 9 (by omega)
    norm_num at hu
    linarith only [hu, hs, mul_le_mul_of_nonneg_right ha he.le]
  have h20 := first_le (by decide : 0 < 20) hn hp
  norm_num at h20
  have ha' : a ≤ 63/10 := by linarith only [h20]
  have ht := exponential (c := 14*ε) (i := 10) h e (by linarith) (by positivity)
    (by decide) hn (show (0:ℝ) < 5/3 by norm_num) (by
      norm_num
      have hl := log_small (show (0:ℝ)<51/5 by norm_num)
      linarith only [mul_le_mul_of_nonneg_right ha' he.le,
        mul_le_mul_of_nonneg_right hl he.le, he])
  linarith only [ht]


/-- Endpoint for the prescribed-point tolerances, allowing the uniform
small-characteristic correction. -/
theorem prescribed_odd (he : 0 < ε) (hs : ε < 1/100)
    (h : Initial d n (2*ε) a) (ha : a ≤ 9)
    (hr : r ≤ (20/117)*(2*ε)) (e : Energy d n (2*ε) (8*ε) r) :
    4 + 1/2 * exp (117 / (4760*ε)) ≤ (n:ℝ)+1 := by
  have hn : 10 ≤ n := by
    by_contra! hsmall
    have hu := h.short 4 (by omega)
    norm_num at hu
    linarith only [hu, hs, mul_le_mul_of_nonneg_right ha he.le]
  have ht := exponential (c := (4760/117)*ε) (i := 5) h e (by linarith) (by positivity)
    (by decide) hn (show (0:ℝ) < 1/2 by norm_num) (by
      norm_num
      linarith only [mul_le_mul_of_nonneg_right ha he.le,
        mul_le_mul_of_nonneg_right log_fourteen he.le, he])
  rw [show (1:ℝ) / (4760/117*ε) = 117 / (4760*ε) by field_simp] at ht
  linarith only [ht]


/-- Endpoint for the count, allowing the uniform small-characteristic correction. -/
theorem counted_odd (he : 0 < ε) (hs : ε < 1/100)
    (h : Initial d n (ε/2) a) (ha : a ≤ 9)
    (hr : r ≤ (20/117)*(ε/2)) (e : Energy d n (ε/2) (4*ε) r) :
    4 + exp (117 / (1658*ε)) ≤ (n:ℝ)+1 := by
  have hn : 14 ≤ n := by
    by_contra! hsmall
    have hu := h.short 6 (by omega)
    norm_num at hu
    linarith only [hu, hs, mul_le_mul_of_nonneg_right ha he.le]
  have ht := exponential (c := (1658/117)*ε) (i := 7) h e (by linarith) (by positivity)
    (by decide) hn (show (0:ℝ) < 1 by norm_num) (by
      norm_num
      have hl := log_small (show (0:ℝ)<11 by norm_num)
      linarith only [mul_le_mul_of_nonneg_right ha he.le,
        mul_le_mul_of_nonneg_right hl he.le, he])
  rw [show (1:ℝ) / (1658/117*ε) = 117 / (1658*ε) by field_simp] at ht
  linarith only [ht]


end ABCHeight.Length
