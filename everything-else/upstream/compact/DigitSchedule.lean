module

public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import all OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
A revised schedule for OpenAI's box expansion at commit 0a7d702.
In the bounds of ExpansionScheduleProof.lean, the coarse overhead
is paid at the lower scale s^40, independently of the actual initial
box L. The actual strip still has the full exponent L / (16*s).
The proof uses the private pointwise estimates in that file.
-/
noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport

open Transport.Expansion Real

/-- Use the next grid point rather than the coarse doubling bound. -/
public theorem hub_on_grid {s : ℝ} (hs : 10^10 ≤ s) :
    ∃ B, (∃ j : ℕ, B = level s (88000000000000000000000000 * s^46) j) ∧
       1152000000000000000000000000000000*s^55+72000000000000000000000000000000*s^54 ≤ B ∧ B ≤ 1152000000000000000000000000000000*s^55 + 288000000000000000000000000000000*s^54 := by
  let r := 1 + 1 / (8*s)
  let u := 88000000000000000000000000 * s^46
  let x := 1152000000000000000000000000000000*s^55+72000000000000000000000000000000*s^54
  have sp : 0 < s := by linarith
  have up : 0 < u := by unfold u; positivity
  have ux : u ≤ x := by unfold u x; scl only [hs]
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  obtain ⟨j,h,h'⟩ := exists_nat_pow_near ((one_le_div up).mpr ux) hr
  refine ⟨_,⟨j+1,rfl⟩,((div_lt_iff₀ up).mp h').le,?_⟩
  change r^(j+1)*u ≤ _
  rw [pow_succ', mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ up).mp h) (by linarith : 0 ≤ r)).trans ?_
  unfold r x
  have hh : s^54 ≤ 8*s^55 := by scl only [hs]
  field_simp
  linarith

private lemma fund_at_floor {s R U L a X Y w : ℝ}
    (H : Large s R U) (low : U ≤ L)
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s U ^ 2 * (Y / strip s L) * w)
      (overhead s U ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le (low.trans hX)
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have HL : Large s R L := ⟨H.s_min,H.bound,H.initial.trans low⟩
  have first := HL.funded apos ha hX hY hw
  refine ⟨first.scale,first.pos,first.small,first.tiny,first.offsets,?_,?_⟩
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s U := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s U * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le (low.trans hX) hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s U * (overhead s U * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap

/-- Same lower bound, grid and fees as the published schedule, but
the cost and leakage exponents differ by only twice the fixed overhead. -/
public theorem sharp_schedule {s a L : ℝ}
    (hs : 10^6 ≤ s) (apos : 0 < a) (ha : 1/a ≤ s^5)
    (hL : (s^5)^8 ≤ L) (j : ℕ) :
    ∃ σ h ℓ : ℕ → ℝ,
      (∀ i < j, strip s L * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
      (∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
      (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp (L / (16*s) + s^40) ∧
      (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / (16*s) + s^40) := by
  have s1 : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans hs
  have s7 : s ≤ s^5 := le_self_pow₀ s1 (by decide)
  have H : Large s (s^5) L := ⟨hs,s7,hL⟩
  have H₀ : Large s (s^5) (s^40) := ⟨hs,s7,by rw [← pow_mul]⟩
  have low : s^40 ≤ L := by simpa only [← pow_mul] using hL
  let O := overhead s (s^40)
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have hO : O^3 ≤ exp (s^40) := by
    unfold O overhead
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    scl only [hs]
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ O := by
    refine le_trans ?_ (H₀.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith
  refine ⟨σ, fun i => O^2 * (Y / strip s L) * w i,
    fun i => O^2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact fund_at_floor H₀ low apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ O^2 * (Y / strip s L) * O := by
        exact mul_le_mul_of_nonneg_left (by linarith only [wo]) (mul_nonneg (sq_nonneg O) (div_nonneg yp.le dp.le))
      _ = Y * (O^3 / strip s L) := by ring
      _ ≤ Y * (exp (s^40) / strip s L) := by gcongr
      _ = _ := by rw [strip,← Real.exp_sub,neg_div,sub_neg_eq_add,add_comm]
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ O * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    calc
      _ ≤ O^2 * (O * strip s L) := mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
      _ = O^3 * strip s L := by ring
      _ ≤ exp (s^40) * strip s L := mul_le_mul_of_nonneg_right hO dp.le
      _ = _ := by rw [strip,← Real.exp_add,add_comm]



/-- Only the target leg uses k rather than X for the cost. The two
logarithmic inequalities here expose the needed digit threshold. -/
public theorem hub_bounds {s L k : ℝ} (hs : 10^10 ≤ s)
    (lo : 1152000000000000000000000000000000*s^55+72000000000000000000000000000000*s^54 ≤ L) (hi : L ≤ 1152000000000000000000000000000000*s^55 + 288000000000000000000000000000000*s^54)
    (hk : exp (72000000000000000000000000000000 * (s^54+s^53)) ≤ k) :
    exp (L / (16*s) + s^40) ≤ k / s^8 ∧
    2 * exp (-L / (16*s) + s^40) ≤ exp (-(72000000000000000000000000000000*s^54)) / 7 := by
  have sp : 0 < s := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ exp (L/(16*s) + s^40) * exp (s^8) :=
        mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le
      _ ≤ exp (72000000000000000000000000000000 * (s^54+s^53)) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have h1 : 16*s^41 ≤ s^54 := by scl only [hs]
        have h2 : 16*s^9 ≤ s^54 := by scl only [hs]
        field_simp
        linarith only [hi,h1,h2,pow_pos sp 54]
      _ ≤ k := hk
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 7),mul_right_comm]
    calc
      _ ≤ exp 13 * exp (-L/(16*s) + s^40) :=
        mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (13:ℝ)]) (exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have h1 : 32*s^41 ≤ s^54 := by scl only [hs]
        have h2 : 416*s ≤ s^54 := by scl only [hs]
        field_simp
        linarith only [lo,h1,h2,pow_pos sp 54]

end OAI.NumberTheory.ABC.DigitTransport
