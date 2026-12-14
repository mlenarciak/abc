import Extraction
import LengthParameters

/-!
# A table-free length bound from a uniform degree estimate

Only the first two section degrees need independent control. If a
constant additive loss is paid in every subsequent degree estimate,
it adds just once to the starting average.
-/

noncomputable section

open Real

namespace ABCHeight.Descent

variable {F : ℕ → ℝ → Prop} {S d : ℕ → ℝ} {n base : ℕ}
    {f D B Ω A E ε b κ : ℝ}

/-- The normalized energy inequalities, with final section index `n+1`. -/
structure Energy (F : ℕ → ℝ → Prop) (S d : ℕ → ℝ) (n : ℕ) (b ε : ℝ) : Prop where
  start : S 2 ≤ b
  last : d (n+1) = 1/ε
  cost : ∀ i, 2 ≤ i → i ≤ n →
    ∃ L, F i L ∧ (i:ℝ) * (d (i+1) - S i) ≤ 2*L
  update : ∀ i, 2 ≤ i → i < n →
    S (i+1) ≤ S i + (d (i+1) - S i) / ((i:ℝ)+1)

theorem corrected_average {x s t u : ℝ} (hx : 0 < x)
    (hu : u ≤ s + (t-s)/(x+1)) :
    u + 2*E/(x+1) ≤ s + 2*E/x + (t - (s + 2*E/x))/(x+1) := by
  refine le_trans (add_le_add_left hu _) ?_
  apply le_of_eq
  field_simp
  ring

/-- No finite numerical tests besides the parameter margin and initial bound. -/
theorem Energy.uniform (H : Energy F S d n b ε) (hn : 2 ≤ n) (he : 0 < ε)
    (ha : 0 < A) (hk : b + E ≤ ceiling A κ 2)
    (deg : ∀ i L, F i L → L ≤ A*i + E) :
    1/(2*A*ε) + κ ≤ log ((n:ℝ)+1) := by
  let U (i : ℕ) := S i + 2*E/i
  have H' : Tail U d 2 n A κ := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [U]
      linarith only [hk, H.start]
    · intro i hi hin
      obtain ⟨L, hl, hL⟩ := H.cost i hi hin
      have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      unfold U
      field_simp
      linarith only [hL, deg i L hl]
    intro i hi hin
    unfold U
    rw [Nat.cast_succ]
    exact corrected_average (by exact_mod_cast (show 0 < i by omega)) (H.update i hi hin)
  exact H'.length ha hn he H.last

/-- Linear induction followed by the normalized energy estimate. -/
theorem Energy.prefix_length (H : Energy F S d n b ε) (hn : 2 ≤ n) (he : 0 < ε)
    (p : Parameters base f D B Ω A E) (hd : D ≤ A) (ha : 0 < A)
    (hk : b + E ≤ ceiling A κ 2)
    (small : ∀ i ≤ base, ∀ L, F i L → L ≤ D*i + E)
    (step : ∀ i > base, PrefixStep F i base f D B Ω) :
    1/(2*A*ε) + κ ≤ log ((n:ℝ)+1) := by
  have hs : ∀ i ≤ base, ∀ L, F i L → L ≤ A*i + E := by
    intro i hi L hl
    exact (small i hi L hl).trans (add_le_add (mul_le_mul_of_nonneg_right hd
      (Nat.cast_nonneg i)) le_rfl)
  apply H.uniform hn he ha hk
  intro i L hi
  refine (degree_bound p hs step i L hi).trans (add_le_add le_rfl ?_)
  unfold slack
  split
  · exact le_rfl
  · exact p.e

end ABCHeight.Descent
