module

public import DelayedFunding
import all DelayedFunding
import all OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof
import Mathlib.Tactic
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
Square-root schedule with deferred removal. Adapted from
DigitSchedule and from OpenAI, openai/math 0a7d702,
Transport/ExpansionScheduleProof (Apache-2.0).
-/
namespace OAI.NumberTheory.ABC.Transport.Delayed

open Expansion Real

private lemma fund_at_floor {s R U L a X Y w : ℝ}
    (H : Large s R U) (low : U ≤ L)
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hz : 4*s*L ≤ Y) (hw : w = sqrt (X / Y)) :
    Fund s a X Y (exp (-X/16) + exp (-L/16) * w)
      (overhead s U ^ 2 * (Y / exp (-L/16)) * w)
      (overhead s U ^ 2 * (exp (-X/16) + exp (-L/16) * w)) := by
  let σ := exp (-X/16) + exp (-L/16) * w
  have xs := H.L_pos.trans_le (low.trans hX)
  have ys := xs.trans_le hY
  have ds : 0 < exp (-L/16) := Real.exp_pos _
  have dx : 0 < exp (-X/16) := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have hs := H.s_pos
  have hσ : exp (-X/16) ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have HL : Large s R L := ⟨H.s_min,H.bound,H.initial.trans low⟩
  have first := HL.funded apos ha hX hY hw
  have hs₀ (Z : ℝ) (hp : 0 < Z) : exp (-Z/16) ≤ strip s Z := by
    refine exp_le_exp.mpr ?_
    field_simp
    linarith only [H.s_one]
  have hσ' : σ ≤ strip s X + strip s L * w :=
    add_le_add (hs₀ X xs) (mul_le_mul_of_nonneg_right (hs₀ L (H.L_pos.trans_le low)) wp.le)
  refine ⟨first.scale,sp,hσ'.trans first.small,hσ'.trans first.tiny,offset H (low.trans hX) hσ,?_,?_⟩
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat : X / σ ≤ Y / exp (-L/16) * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * exp (-L/16) = Y * w * (exp (-L/16) * w) := by linear_combination -exp (-L/16) * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s U := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s U * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (Delayed.charge_le H (low.trans hX) hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s U * (overhead s U * q * (Y / exp (-L/16) * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    have hL : s^4 ≤ L := (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans HL.initial)
    have hfin : exp (-Y/(32*s)) ≤ σ := by
      refine (end_taper H.s_min hL hX hY hz).trans ?_
      rw [← hw]
      exact le_add_of_nonneg_left dx.le
    exact Delayed.leakage H apos ha hσ hfin hcap

/-- The end comparison removes the factor s in the leakage exponent. -/
public theorem delayed_schedule {s a L : ℝ}
    (hs : 10^6 ≤ s) (apos : 0 < a) (ha : 1/a ≤ s^4)
    (hL : (s^4)^8 ≤ L) (j : ℕ) (hz : 4*s*L ≤ level s L j) :
    ∃ σ h ℓ : ℕ → ℝ,
      (∀ i < j, exp (-L/16) * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
      (∀ i < j, Fund s a (level s L i) (level s L j) (σ i) (h i) (ℓ i)) ∧
      (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp (L / 16 + s^32) ∧
      (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / 16 + s^32) := by
  have s1 : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans hs
  have s7 : s ≤ s^4 := le_self_pow₀ s1 (by decide)
  have H : Large s (s^4) L := ⟨hs,s7,hL⟩
  have H₀ : Large s (s^4) (s^32) := ⟨hs,s7,by rw [← pow_mul]⟩
  have low : s^32 ≤ L := by simpa only [← pow_mul] using hL
  let O := overhead s (s^32)
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := exp (-(level s L i)/16) + exp (-L/16) * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < exp (-L/16) := Real.exp_pos _
  have hO : O^3 ≤ exp (s^32) := by
    unfold O overhead
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    scl only [hs]
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ O := by
    refine le_trans ?_ (H₀.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith
  refine ⟨σ, fun i => O^2 * (Y / exp (-L/16)) * w i,
    fun i => O^2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact fund_at_floor H₀ low apos ha (H.le_level i) (H.level_mono hi.le) hz rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ O^2 * (Y / exp (-L/16)) * O := by
        exact mul_le_mul_of_nonneg_left (by linarith only [wo]) (mul_nonneg (sq_nonneg O) (div_nonneg yp.le dp.le))
      _ = Y * (O^3 / exp (-L/16)) := by ring
      _ ≤ Y * (exp (s^32) / exp (-L/16)) := by gcongr
      _ = _ := by rw [← Real.exp_sub,neg_div,sub_neg_eq_add,add_comm]
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ O * exp (-L/16) := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * exp (-L/16) + exp (-L/16) * ∑ i ∈ Finset.range j, w i := by
          gcongr
          have H' : Large s (s^4) (s*L) :=
            ⟨hs,s7,hL.trans (le_mul_of_one_le_left H.L_pos.le s1)⟩
          have bridge (x : ℝ) : strip s (s*x) = exp (-x/16) := by
            have := H.s_pos
            rw [strip]
            congr 1
            field_simp
          have hlevel (i : ℕ) : level s (s*L) i = s * level s L i := by
            unfold level
            ring
          simpa only [hlevel, bridge] using H'.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * exp (-L/16) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    calc
      _ ≤ O^2 * (O * exp (-L/16)) := mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
      _ = O^3 * exp (-L/16) := by ring
      _ ≤ exp (s^32) * exp (-L/16) := mul_le_mul_of_nonneg_right hO dp.le
      _ = _ := by rw [← Real.exp_add,add_comm]




#print axioms delayed_schedule
end OAI.NumberTheory.ABC.Transport.Delayed
