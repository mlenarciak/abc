import CappedSum

/-!
# A uniform degree estimate from shorter prefixes

The statement takes a finite starting table and the prefix inequality
as hypotheses. All real logarithms and the infinite passage above the
starting table are treated inside Lean.
-/

noncomputable section

open Real

namespace ABCHeight.Descent

/-- Analytic requirements for induction above the finite table.
The slope after slot `base` is `A`, with no logarithmic term. -/
structure Parameters (base : ℕ) (f D B Ω A E : ℝ) : Prop where
  fraction : 0 < f
  fraction_lt : f < 1
  a : 0 ≤ A
  e : 0 ≤ E
  leading : D + f*Ω + A*f*(1 + log (1/f)) ≤ A
  margin : B + E ≤ f*base * (Ω + A*log (1/f))

def shift (base : ℕ) (f x : ℝ) : ℝ := f * (x - base)

/-- A family of attainable weights indexed by the number of slots. -/
def PrefixStep (F : ℕ → ℝ → Prop) (n base : ℕ) (f D B Ω : ℝ) : Prop :=
  ∀ L, F n L → ∃ W : ℕ → ℝ, W 0 = 0 ∧ W n ≤ L ∧
    (∀ i < n, W i ≤ 0 ∨ ∃ l, F i l ∧ W i ≤ l) ∧
    L ≤ D*n + B + shift base f n * Ω + debit (shift base f n) W n

variable {base n : ℕ} {f D B Ω A E : ℝ}

theorem Parameters.gap (p : Parameters base f D B Ω A E) (hn : base < n) :
    0 < shift base f n ∧ shift base f n < n := by
  have hb : (base:ℝ) < n := by exact_mod_cast hn
  have hx := sub_pos.mpr hb
  refine ⟨mul_pos p.fraction hx, ?_⟩
  unfold shift
  linarith only [mul_lt_mul_of_pos_right p.fraction_lt hx, Nat.cast_nonneg (α := ℝ) base]

theorem Parameters.charge (p : Parameters base f D B Ω A E) (hn : base < n) :
    D*n + B + shift base f n * Ω + A * mass (shift base f n) n + E ≤ A*n := by
  obtain ⟨hh, hs⟩ := p.gap hn
  have hn' := lt_trans hh hs
  have hf := p.fraction
  have ht : shift base f n * (log ((n:ℝ) / shift base f n) - log (1/f)) ≤ f*base := by
    refine (mul_le_mul_of_nonneg_left (log_upper (by positivity)
      (by positivity)) hh.le).trans ?_
    apply le_of_eq
    field_simp
    unfold shift
    ring
  rw [mass, ite_eq_right (not_le.mpr hs)]
  have he := mul_le_mul_of_nonneg_left ht p.a
  unfold shift at he ⊢
  linarith only [mul_le_mul_of_nonneg_right p.leading hn'.le, p.margin, he]

def slack (base i : ℕ) (E : ℝ) : ℝ := if i ≤ base then E else 0

/-- Only the initial table can require an additive allowance. -/
theorem degree_bound {F : ℕ → ℝ → Prop} (p : Parameters base f D B Ω A E)
    (start : ∀ i ≤ base, ∀ l, F i l → l ≤ A*i + E)
    (step : ∀ i > base, PrefixStep F i base f D B Ω) :
    ∀ n L, F n L → L ≤ A*n + slack base n E := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n base with hn | hn
    · simpa only [slack, ite_eq_left hn] using start n hn
    intro L hL
    obtain ⟨W, hz, hw, hp, hl⟩ := step n hn L hL
    obtain ⟨hh, hs⟩ := p.gap hn
    have he := p.e
    have ha := p.a
    refine le_trans (finish_prefix ha he hh hs hz ?_ hw hl (p.charge hn)) ?_
    · intro i hi
      rcases hp i hi with h0 | ⟨l, hli, hul⟩
      · exact h0.trans (by positivity)
      have em : slack base i E ≤ E := by unfold slack; split <;> first | exact he | exact le_rfl
      exact hul.trans ((ih i hi l hli).trans (add_le_add le_rfl em))
    apply le_add_of_nonneg_right
    unfold slack
    split <;> first | exact he | exact le_rfl

end ABCHeight.Descent
