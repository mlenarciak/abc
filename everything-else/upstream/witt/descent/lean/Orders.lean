import SectionCosts
import CheckedLength

/-!
# Normalized hypotheses without a starting table

The polynomial inputs are upper bounds for each attainable prefix,
together with the relation between the top weight and its section degree.
The mean, alternating estimates, and all comparisons with the finite
integer tables are derived in the proof.
-/

noncomputable section

open Finset Real

namespace ABCHeight.Descent.Check

/-- Last degree at section `n+1`. The bound on `F` at rank zero is
formal. One can take `F 0 L` to mean `L = 0`. -/
structure Orders (v : Profile) (base : ℕ) (f D B Ω : ℝ)
    (F : ℕ → ℝ → Prop) (d : ℕ → ℝ) (n : ℕ) (ε : ℝ) : Prop where
  length : 2 ≤ n
  eps : 0 < ε
  small_eps : ε < 1/100
  last : d (n+1) = 1/ε
  initial : Initial v d n
  energy : ∀ i, 2 ≤ i → i ≤ n →
    ∃ L, F i L ∧ (i:ℝ) * d (i+1) ≤ (∑ j ∈ range (i+1), d j) + 2*L
  zero : ∀ L, F 0 L → L ≤ 0
  first : ∀ L, F 1 L → L ≤ (v.twiceOrigin:ℝ)/2
  ranks : ∀ i, 2 ≤ i → i ≤ base → ∀ L, F i L →
    L ≤ (numerator v i : ℝ)/(6*((i:ℝ)+2))
  step : ∀ i > base, PrefixStep F i base f D B Ω

variable {F : ℕ → ℝ → Prop} {d : ℕ → ℝ} {n i : ℕ} {ε : ℝ}
    {v : Profile} {base : ℕ} {f D B Ω : ℝ}

theorem Orders.data (q : Orders v base f D B Ω F d n ε)
    (hi : if v.p < 5 then 150 * v.twiceOrigin ≤ v.initial
                        else 125 * v.twiceOrigin ≤ v.initial) :
    SectionData v base f D B Ω F (mean d) d n ε := by
  refine ⟨q.length, q.eps, q.small_eps, ?_, ?_, ?_, q.step⟩
  · refine ⟨q.initial.start q.length hi, q.last, ?_, ?_⟩
    · intro i hi hin
      obtain ⟨L, hl, hh⟩ := q.energy i hi hin
      refine ⟨L, hl, ?_⟩
      have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      rw [mean, mul_sub, mul_div_cancel₀ _ hp.ne']
      linarith only [hh]
    intro i hi _
    exact (mean_update d hi).le
  · exact fun _ _ hin _ => q.initial.prior hin
  intro i hi L hl
  rcases Nat.eq_zero_or_pos i with hz | hp
  · subst i
    simpa only [T, weight, ite_eq_left, val, Nat.cast_zero, zero_div] using q.zero L hl
  rcases eq_or_lt_of_le (show 1 ≤ i from hp) with he | hh
  · subst i
    simpa [T, weight, even_cost] using q.first L hl
  unfold T weight
  rw [ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1)]
  refine (q.ranks i (by omega) hi L hl).trans (le_trans ?_ (val_up _ (by omega : 0 < 6*(i+2))))
  apply le_of_eq
  rw [val, Nat.cast_mul, mul_div_cancel_left₀ _ (by norm_num [unit] : (unit:ℝ) ≠ 0)]
  push_cast
  rfl

end ABCHeight.Descent.Check
