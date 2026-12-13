module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import WideTarget
public import SignedLine
import DigitTransport.Bounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain
import DigitTransport.OneTarget

/-!
Applying the transfer to a line with a signed loss.  With degree padding the constants are
displayed before any asymptotic simplification.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational

namespace Setup

theorem wide_signed_build (line : SignedLine) (C : Setup)
    (hε' : C.ε ≤ 1 / 8) (hi : 1 ≤ C.ε * (log C.s + 321/125)) (bad : C.wideDeficit) :
    Nonempty (Example C.toParams ℚ) := by
  let θ := C.ε / 2
  let L := 6 - 1459/500 * θ / C.s * ((C.T : ℝ) - 2)
  have he : 0 < θ := half_pos C.pos
  have he' : θ ≤ 1 / 16 := by unfold θ; linarith only [hε']
  have hl : 1 / 2 ≤ θ * (log C.s + 321/125) := by unfold θ; linarith only [hi]
  have hs : 10000 ≤ C.s := by
    exact_mod_cast ((by norm_num : (10000 : ℝ) ≤ 10^10).trans C.s_lo)
  have ht : C.s ^ 3 + 2 ≤ C.T :=
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)) _).trans
      C.length_bound_le_degree
  have hn : Witness C.s C.T (501/125 * θ) L := line he he' hl hs ht
  have hk : 10 ≤ (C.T : ℝ) := by
    exact_mod_cast ((by decide : 10 ≤ 3^3 + 2).trans
      ((Nat.add_le_add_right (Nat.pow_le_pow_left C.s3 3) 2).trans ht))
  have hs' := C.s_pos
  refine C.wideBuild hn ?_ ?_ bad
  · have hL : (C.s : ℝ) * L =
        C.s * 6 - 1459/500 * θ * ((C.T : ℝ) - 2) := by
      unfold L
      field_simp
    rw [mul_add (C.s : ℝ), hL, ← mul_assoc (C.s:ℝ), C.sρ]
    unfold θ d
    linarith only [C.τT, C.τT', C.small]
  · have hL : L ≤ 6 := sub_le_self _ (mul_nonneg (by positivity) (by linarith only [hk]))
    unfold w θ
    linarith only [C.τT', hL]

end Setup

/-- A saving proportional to the logarithm carried by valuation-one factors. -/
theorem weighted_radical (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 321/125)) :
    (1 - (1591/500 * ε + 2 / P.s + 40 / (P.s:ℝ))) * t.H - 11/125 * ε * log t.a +
      109/100 * ε * excess t < t.R := by
  let C : Setup := ⟨P, t, ε, he, by linarith only [he'], hp⟩
  by_contra! h
  have bad : C.wideDeficit := by
    refine ⟨he', ?_⟩
    change t.R ≤ (1 - (1591/500 * ε + 2 / P.s + 40 * (1 / (P.s:ℝ)))) * t.H -
      11/125 * ε * log t.a + 109/100 * ε * excess t
    rwa [mul_one_div]
  obtain ⟨e⟩ := C.wide_signed_build line he' hi bad
  exact one_target _ _ e

theorem wide_radical (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 321/125)) :
    (1 - (1591/500 * ε + 2 / P.s + 40 / (P.s:ℝ))) * t.H - 11/125 * ε * log t.a < t.R := by
  have hm := excess_nonneg t
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity))
    (weighted_radical line P t hp he he' hi)

theorem wide_general (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 321/125)) :
    (1 - (327/100 * ε + 2 / P.s + 40 / (P.s:ℝ))) * t.H < t.R := by
  have ha : log t.a ≤ t.H := ABC.Rational.Probes.entry_le t 0
  exact lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left ha he.le])
    (wide_radical line P t hp he he' hi)

lemma last_excess (t : Triple) (ha : t.a = 1) :
    2 * t.R - 2 * log (radical t.b) - t.H ≤ excess t := by
  have hr := sum_log_rad t
  rw [Fin.sum_univ_three] at hr
  change log (radical t.a) + log (radical t.b) + log (radical t.c) = t.R at hr
  have h1 : radical t.a = 1 := by rw [ha]; simp [ABC.radical]
  rw [h1, Nat.cast_one, log_one, zero_add] at hr
  have h2 : firstMass (t.val 2) ≤ excess t :=
    Finset.single_le_sum (f := fun i => firstMass (t.val i))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ _)
  apply le_trans _ h2
  change _ ≤ max 0 (2 * log (radical t.c) - t.H)
  exact le_max_of_le_right (by linarith only [hr])

/-- When the smaller summand is one and the other summand has bounded
radical, the error term itself improves the saving on the last block. -/
theorem smooth_radical (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    (ha : t.a = 1) (hb : log (radical t.b) ≤ 100)
    {ε η : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 321/125))
    (hbudget : (523/250 + 109/50 * η) * ε + 2 / P.s + 41 / (P.s:ℝ) ≤ η) :
    (1 - η) * t.H < t.R := by
  let C : Setup := ⟨P, t, ε, he, by linarith only [he'], hp⟩
  have hw := weighted_radical line P t hp he he' hi
  rw [ha, Nat.cast_one, log_one, mul_zero, sub_zero] at hw
  have hτ : 100 ≤ 1 / (P.s:ℝ) * t.H := C.τH
  have hR : 109/50 * ε * log (radical t.b) ≤ 1 / (P.s:ℝ) * t.H := by
    refine le_trans ?_ hτ
    have hu := mul_le_mul_of_nonneg_left hb he.le
    linarith only [hu, he']
  have hu : 0 < 1 - 109/50 * ε := by linarith only [he']
  have hH := t.H_pos
  apply lt_of_mul_lt_mul_left _ hu.le
  linear_combination hw + (109/100 * ε) * last_excess t ha + hR + t.H * hbudget

/-- A concrete length sufficient for deficit 1/16. -/
theorem smooth_sixteenth (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    (ha : t.a = 1) (hb : log (radical t.b) ≤ 100) (hs : 167/5 ≤ log P.s) :
    (15/16) * t.H < t.R := by
  rw [show (15/16:ℝ) = 1 - 1/16 by norm_num]
  apply smooth_radical line P t hp ha hb (ε := 1/((167:ℝ)/5 + 321/125)) (by norm_num)
    (by norm_num) (by linarith only [hs])
  have hs2 : (10:ℝ)^10 ≤ (P.s:ℝ) := P.s_lo
  exact le_trans (add_le_add (add_le_add (le_refl _)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) P.s_lo))
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs2)) (by norm_num)

#print axioms weighted_radical
#print axioms wide_radical
#print axioms wide_general
#print axioms smooth_radical
#print axioms smooth_sixteenth

end ABCHeight.Sharp
