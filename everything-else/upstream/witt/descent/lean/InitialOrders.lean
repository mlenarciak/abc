import RealTable

/-!
# Initial section degrees

The bounds use the two-step recurrence and retain the correction to
the initial sum coming from the degree at index zero.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

/-- All degrees are in units of epsilon times the final weight.
The prime parameter is the lower bound on the characteristic. -/
structure Initial (v : Profile) (d : ℕ → ℝ) (n : ℕ) : Prop where
  prime_lb : 3 ≤ v.p
  first : 0 ≤ d 0
  base : d 0 ≤ (v.twiceOrigin : ℝ)/2
  total : ((v.p:ℝ)-1) * (d 0 + d 1) + 2*d 0 ≤ (v.twiceOrigin:ℝ)*v.p
  two : ∀ i, i+2 ≤ n+1 →
    ((i:ℝ)+1) * d (i+2) ≤ d (i+1) + ((i:ℝ)+2) * d i

def mean (d : ℕ → ℝ) (i : ℕ) := (∑ j ∈ range (i+1), d j) / i

variable {v : Profile} {d : ℕ → ℝ} {n i : ℕ}

theorem Initial.start (h : Initial v d n) (hn : 2 ≤ n)
    (hi : if v.p < 5 then 150 * v.twiceOrigin ≤ v.initial
                        else 125 * v.twiceOrigin ≤ v.initial) :
    mean d 2 ≤ val (v.initial*100000) := by
  have ha := h.two 0 (by omega)
  norm_num at ha
  have hp : (3:ℝ) ≤ v.p := by exact_mod_cast h.prime_lb
  have hq : 0 < (v.p:ℝ)-1 := by linarith
  have hl := h.total
  norm_num [mean, Finset.sum_range_succ, val, unit]
  apply (mul_le_mul_iff_left₀ hq).mp
  split at hi
  · rename_i hlt
    have hc : (150:ℝ) * v.twiceOrigin ≤ v.initial := by exact_mod_cast hi
    have hu : (v.p:ℝ) < 5 := by exact_mod_cast hlt
    linarith only [mul_le_mul_of_nonneg_right ha hq.le, hl,
      mul_le_mul_of_nonneg_right hc hq.le,
      mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) v.twiceOrigin),
      mul_nonneg (sub_nonneg.mpr hu.le) h.first]
  rename_i hge
  have hc : (125:ℝ) * v.twiceOrigin ≤ v.initial := by exact_mod_cast hi
  have hu : (5:ℝ) ≤ v.p := by exact_mod_cast (not_lt.mp hge)
  linarith only [mul_le_mul_of_nonneg_right ha hq.le, hl,
    mul_le_mul_of_nonneg_right hc hq.le,
    mul_le_mul_of_nonneg_right h.base (sub_nonneg.mpr hu)]

theorem Initial.pair (h : Initial v d n) :
    d 0 + d 1 ≤ (v.twiceOrigin:ℝ)*v.p / ((v.p:ℝ)-1) := by
  have hp : (3:ℝ) ≤ v.p := by exact_mod_cast h.prime_lb
  rw [le_div_iff₀ (by linarith : 0 < (v.p:ℝ)-1)]
  linarith only [h.total, h.first]

theorem Initial.alternating (h : Initial v d n) (j : ℕ) :
    (2*j ≤ n+1 → d (2*j) ≤ d 0 + (j:ℝ)*(d 0 + d 1)) ∧
    (2*j+1 ≤ n+1 → d (2*j+1) ≤ d 1 + (j:ℝ)*(d 0 + d 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.cast_succ]
    have he : 2*j+2 ≤ n+1 →
        d (2*j+2) ≤ d 0 + ((j:ℝ)+1)*(d 0 + d 1) := by
      intro hi
      have hq := h.two (2*j) hi
      push_cast at hq
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(j:ℝ)+1)
      linarith only [hq, ih.2 (by omega),
        mul_le_mul_of_nonneg_left (ih.1 (by omega)) (by positivity : 0 ≤ 2*(j:ℝ)+2)]
    refine ⟨he, ?_⟩
    intro hi
    have hq := h.two (2*j+1) (by omega)
    rw [show 2*j+1+2 = 2*j+2+1 by omega, show 2*j+1+1 = 2*j+2 by omega] at hq
    push_cast at hq
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(j:ℝ)+1+1)
    linarith only [hq, he (by omega),
      mul_le_mul_of_nonneg_left (ih.2 (by omega)) (by positivity : 0 ≤ 2*(j:ℝ)+1+2)]

end ABCHeight.Descent.Check
