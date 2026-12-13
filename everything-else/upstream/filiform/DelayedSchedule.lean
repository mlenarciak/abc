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

private lemma leakage_tilt {s R L : ℝ} (H : Large s R L) {a X Y σ N : ℝ} (apos : 0 < a) (ha : s^3 * (1 / a) ≤ R^4)
    (hσ : exp (-X/16) ≤ σ) (hY : exp (-Y/(32*s)) ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * (exp (-X/16) + 10*s^3*σ/a + exp (-X/16)) + exp (-Y/(32*s)) ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hR := H.R_pos
  have dpos : 0 < exp (-X/16) := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < (exp (-X/16) + 10*s^3*σ/a + exp (-X/16)) := by positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * (exp (-X/16) + 10*s^3*σ/a + exp (-X/16)) + overhead s L * exp (-Y/(32*s)) :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left (exp_pos _).le H.overhead_one)
    _ = overhead s L * (exp (-X/16) + exp (-X/16) + exp (-Y/(32*s)) + 10 * σ * (s^3 * (1 / a))) := by
        ring
    _ ≤ overhead s L * (3 * σ + 10 * σ * R^4) := by
        rw [show 3*σ = σ+σ+σ by ring]
        gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]

private lemma fund_at_floor {s R U L a X Y w : ℝ}
    (H : Large s R U) (low : U ≤ L)
    (apos : 0 < a) (ha : s^3 * (1 / a) ≤ R^4)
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

  have hL : s^6 ≤ L := (pow_le_pow_left₀ hs.le H.bound 6).trans
    ((pow_le_pow_right₀ H.R_one (show 6 ≤ 8 by decide)).trans HL.initial)
  have he : 1000 * R^4 ≤ exp (L / 16) := by
    refine H.overhead_large.trans (Real.exp_le_exp.mpr ?_)
    have hu := H.L_pos
    have := H.s_one
    calc
      U / (128*s) ≤ U / 16 := div_le_div_of_nonneg_left hu.le (by norm_num) (by linarith)
      _ ≤ L / 16 := by gcongr
  have hw1 : w ≤ 1 := by
    rw [hw]
    exact Real.sqrt_le_one.mpr ((div_le_one ys).mpr hY)
  have hz' : σ ≤ 2 / exp (L / 16) := by
    calc
      σ ≤ exp (-L/16) + exp (-L/16) * 1 := by
        unfold σ
        gcongr

      _ = 2 / exp (L / 16) := by rw [neg_div, Real.exp_neg]; ring
  have htiny : σ ≤ 1 := hz'.trans ((div_le_iff₀ (Real.exp_pos _)).mpr (by
    linarith only [he,one_le_pow₀ (n := 4) H.R_one]))
  have hsmall : σ ≤ a / (2*s^3) := by
    refine hz'.trans ((div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr ?_)
    have h : s^3 ≤ R^4 * a := by
      rwa [← mul_div_assoc, mul_one, div_le_iff₀ apos] at ha
    linarith only [h, mul_le_mul_of_nonneg_right he apos.le, show 0 ≤ a * R^4 by positivity]
  refine ⟨hL.trans hX,sp,hsmall,htiny,offset H (low.trans hX) hσ,?_,?_⟩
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
    have hfin : exp (-Y/(32*s)) ≤ σ := by
      refine (end_taper H.s_min hL hX hY hz).trans ?_
      rw [← hw]
      exact le_add_of_nonneg_left dx.le
    exact leakage_tilt H apos ha hσ hfin hcap

/-- The end comparison removes the factor s in the leakage exponent. -/
public theorem delayed_schedule {s a L : ℝ}
    (hS : 10^10 ≤ s) (apos : 0 < a) (ha : 1/a ≤ 2000000*s^2)
    (hL : (10000000000000 * s^10) ≤ L) (j : ℕ) (hz : 4*s*L ≤ level s L j) :
    ∃ σ h ℓ : ℕ → ℝ,
      (∀ i < j, exp (-L/16) * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
      (∀ i < j, Fund s a (level s L i) (level s L j) (σ i) (h i) (ℓ i)) ∧
      (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp (L / 16 + (10000000000000 * s^10)) ∧
      (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / 16 + (10000000000000 * s^10)) := by
  have hs : 10^6 ≤ s := (by norm_num : (10:ℝ)^6 ≤ 10^10).trans hS
  have s1 : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans hs

  let R := 40 * s * Real.sqrt (Real.sqrt s)
  have sp : 0 < s := by linarith
  have s7 : s ≤ R := by
    have hu := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr s1)) (show 0 ≤ 40*s by positivity)
    unfold R
    linarith
  have R4 : R^4 = 2560000 * s^5 := by
    unfold R
    rw [mul_pow,show (Real.sqrt (Real.sqrt s))^4=((Real.sqrt (Real.sqrt s))^2)^2 by ring,Real.sq_sqrt (Real.sqrt_nonneg s),Real.sq_sqrt sp.le]
    ring
  have bound : R^8 ≤ (10000000000000 * s^10) := by
    rw [show R^8=(R^4)^2 by ring, R4]
    scl only [hS]
  have budget : s^3 * (1/a) ≤ R^4 := by
    rw [R4]
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
    scl only [hS]
  have H : Large s R L := ⟨hs,s7,bound.trans hL⟩
  have H₀ : Large s R ((10000000000000 * s^10)) := ⟨hs,s7,bound⟩
  have low : (10000000000000 * s^10) ≤ L := hL
  let O := overhead s ((10000000000000 * s^10))
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := exp (-(level s L i)/16) + exp (-L/16) * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < exp (-L/16) := Real.exp_pos _
  have hO : O^3 ≤ exp ((10000000000000 * s^10)) := by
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
    exact fund_at_floor H₀ low apos budget (H.le_level i) (H.level_mono hi.le) hz rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ O^2 * (Y / exp (-L/16)) * O := by
        exact mul_le_mul_of_nonneg_left (by linarith only [wo]) (mul_nonneg (sq_nonneg O) (div_nonneg yp.le dp.le))
      _ = Y * (O^3 / exp (-L/16)) := by ring
      _ ≤ Y * (exp ((10000000000000 * s^10)) / exp (-L/16)) := by gcongr
      _ = _ := by rw [← Real.exp_sub,neg_div,sub_neg_eq_add,add_comm]
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ O * exp (-L/16) := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * exp (-L/16) + exp (-L/16) * ∑ i ∈ Finset.range j, w i := by
          gcongr
          have H' : Large s R (s*L) :=
            ⟨hs,s7,H.initial.trans (le_mul_of_one_le_left H.L_pos.le s1)⟩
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
      _ ≤ exp ((10000000000000 * s^10)) * exp (-L/16) := mul_le_mul_of_nonneg_right hO dp.le
      _ = _ := by rw [← Real.exp_add,add_comm]




#print axioms delayed_schedule
end OAI.NumberTheory.ABC.Transport.Delayed
