module

/- Lower bounds for the price comparisons in the compressed schedule.
   Imports use the decoder and box definitions from OpenAI's openai/math
   0a7d702, Apache-2.0, via MaskBudget. -/

public import MaskBudget
import Mathlib.Data.Finset.Sort

public section
noncomputable section

namespace ABCHeight.PriceFloor

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport Real
open Decoder Transport Finset

/-- The superdiagonal count is exact. Each three-element subset has
an ordered list, and its middle element determines the root slot. -/
theorem sum_steps (s : ℕ) : ∑ r : Root s, r.step = (s+2).choose 3 := by
  refine le_antisymm (root_sum s) ?_
  let f : (Σ r : Root s, Fin r.step) → ↥(powersetCard 3 (range (s+2))) :=
    fun ⟨r,k⟩ => ⟨{r.i.val, r.i.val+k.val+1, r.j.val+1}, by
      have hk := k.isLt
      unfold Root.step at hk
      apply mem_powersetCard.mpr
      constructor
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        exact mem_range.mpr (by omega)
      · rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
        · simp only [mem_singleton]; omega
        · simp only [mem_insert,mem_singleton]; omega⟩
  have hf : Function.Surjective f := by
    rintro ⟨S,hS⟩
    obtain ⟨hi,hc⟩ := mem_powersetCard.mp hS
    let a := S.orderEmbOfFin hc
    let i := a 0
    let j := a 1
    let k := a 2
    have ij : i < j := a.strictMono (by decide)
    have jk : j < k := a.strictMono (by decide)
    have km : k < s+2 := mem_range.mp (hi (S.orderEmbOfFin_mem hc 2))
    let r : Root s := ⟨⟨i,by omega⟩,⟨k-1,by omega⟩,by
      apply Fin.mk_lt_mk.mpr; omega⟩
    let v : Fin r.step := ⟨j-i-1,by change _ < k-1-i; omega⟩
    refine ⟨⟨r,v⟩,Subtype.ext ?_⟩
    change ({i,i+(j-i-1)+1,k-1+1} : Finset ℕ) = S
    rw [show i+(j-i-1)+1 = j by omega, show k-1+1 = k by omega]
    apply Finset.eq_of_subset_of_card_le
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨S.orderEmbOfFin_mem hc 0,S.orderEmbOfFin_mem hc 1,S.orderEmbOfFin_mem hc 2⟩
    · rw [hc,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
      · simp only [mem_singleton]; omega
      · simp only [mem_insert,mem_singleton]; omega
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,card_powersetCard,card_range]
    using Fintype.card_le_of_surjective f hf

theorem box_lower (s : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (s:ℝ)^3 * L / 6 ≤ log (Fintype.card (Box s L)) := by
  have h : (s:ℝ)^3 ≤ 6 * (∑ r : Root s,(r.step:ℝ)) := by
    have e : 6 * (∑ r : Root s,(r.step:ℝ)) = s * (((s:ℝ)+1)*((s:ℝ)+2)) := by
      have t := congrArg (6 * ·) (sum_steps s)
      trans 6 * (((s+2).choose 3:ℕ):ℝ)
      · exact_mod_cast t
      have t' := (Nat.descFactorial_eq_factorial_mul_choose (s+2) 3).symm
      norm_num [Nat.descFactorial] at t'
      exact_mod_cast t'
    rw [e]
    linarith only [sq_nonneg (s:ℝ), Nat.cast_nonneg (α:=ℝ) s]
  rw [le_log_iff_exp_le (by exact_mod_cast Fintype.card_pos),
    Fintype.card_congr Box.equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  calc
    _ ≤ exp (∑ r : Root s, (r.step:ℝ) * L) := by
      rw [← sum_mul,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right h hL]
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun _ _ => Nat.le_ceil _)

/-- We weaken all comparisons by discarding nonnegative fees. They
are assumptions on the proof architecture, not on abc triples. -/
structure Prices where
  s : ℕ
  A : ℝ
  L : ℝ
  B : ℝ
  γ : ℝ
  β : ℝ
  κ : ℝ
  lam : ℝ
  t : ℝ
  g : ℝ
  length : 1 ≤ (s:ℝ)
  a_pos : 0 ≤ A
  l_pos : 0 ≤ L
  b_pos : 0 < B
  γ_pos : 0 ≤ γ
  β_pos : 0 ≤ β
  κ_pos : 0 ≤ κ
  t_pos : 0 ≤ t
  degree : ((s:ℝ)+3)*γ ≤ 1/10000
  jets : β*(4*(s:ℝ)^2) ≤ 1/(s:ℝ)^2*γ
  first_mask : log (Fintype.card (Box s A)) ≤ B
  hub_mask : log (Fintype.card (Box s L)) ≤ g * B
  first_leak : exp (-A / (16*s)) ≤ exp (-lam * B)
  hub_leak : exp (-L / (16*s)) ≤ exp (-κ * B)
  labels : 40 ≤ β*κ/2
  vertical : t * g ≤ β * lam / 2

/-- The one-channel price comparison for many uncommon errors. -/
theorem label_rate {m N n β κ B : ℝ} (hm : 0 < m) (hmN : m ≤ N)
    (hn : 0 < n) (hb : 0 < B) (lo : 40*n*B ≤ log m)
    (paid : log N + β*n/2 * (-κ * B) ≤ 0) : 40 ≤ β*κ/2 := by
  apply le_of_mul_le_mul_right _ (mul_pos hn hb)
  linarith only [lo,log_le_log hm hmN,paid]

namespace Prices

variable (p : Prices)
local notation "s" => (p.s:ℝ)

private lemma sp : 0 < s := zero_lt_one.trans_le p.length

theorem beta_upper : p.β * s^5 ≤ 1/40000 := by
  have h := p.jets
  rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos p.sp _)] at h
  linarith only [mul_le_mul_of_nonneg_right h p.sp.le,p.degree,p.γ_pos]

theorem lambda_upper : p.lam * s^4 ≤ 3/8 := by
  have h := exp_le_exp.mp p.first_leak
  rw [div_le_iff₀ (mul_pos (by norm_num) p.sp)] at h
  apply le_of_mul_le_mul_right _ p.b_pos
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg p.sp.le 3),
    (box_lower _ p.a_pos).trans p.first_mask]

theorem kappa_lower : 3200000 * s^5 ≤ p.κ := by
  linarith only [mul_le_mul_of_nonneg_right p.beta_upper p.κ_pos,
    mul_le_mul_of_nonneg_right p.labels (pow_nonneg p.sp.le 5)]

theorem output_lower : 8000000 * s^9 ≤ p.g := by
  have h := exp_le_exp.mp p.hub_leak
  rw [div_le_iff₀ (mul_pos (by norm_num) p.sp)] at h
  apply le_of_mul_le_mul_right _ p.b_pos
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg p.sp.le 3),
    (box_lower _ p.l_pos).trans p.hub_mask,
    mul_le_mul_of_nonneg_right p.kappa_lower (mul_nonneg (pow_nonneg p.sp.le 4) p.b_pos.le),
    mul_nonneg (pow_nonneg p.sp.le 9) p.b_pos.le]

theorem offset_upper : p.t * s^18 ≤ 1/1600000000000 := by
  have h := (mul_le_mul_of_nonneg_left p.output_lower p.t_pos).trans p.vertical
  have hu := mul_le_mul_of_nonneg_left p.lambda_upper
    (mul_nonneg p.β_pos (pow_nonneg p.sp.le 5))
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg p.sp.le 9),hu,p.beta_upper]

private lemma off_sq : (p.t * s^18)^2 ≤ (1/1600000000000:ℝ)^2 :=
  pow_le_pow_left₀ (mul_nonneg p.t_pos (pow_nonneg p.sp.le 18)) p.offset_upper 2

/-- For the fixed packet allowance of the concrete proof the power 54 is forced. -/
theorem packet_floor (wire : p.g * (s^4/25000000) ≤ 3/5 * (p.t^2*p.B)) :
    4 * 10^30 * s^54 ≤ p.κ*p.B := by
  have h := (mul_le_mul_of_nonneg_right p.output_lower
    (div_nonneg (pow_nonneg p.sp.le 4) (by norm_num : (0:ℝ) ≤ 25000000))).trans wire
  have b : 13 * 10^23 * s^49 ≤ p.B := by
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg p.sp.le 36),
      mul_le_mul_of_nonneg_right p.off_sq p.b_pos.le,p.b_pos]
  linarith only [mul_le_mul_of_nonneg_right p.kappa_lower p.b_pos.le,
    mul_le_mul_of_nonneg_left b (pow_nonneg p.sp.le 5), pow_nonneg p.sp.le 54]

/-- Retaining the logarithmic packet loss still forces s^53 log s. -/
theorem logarithmic_floor (wire : p.g * (s^3*log s) ≤ p.t^2*p.B) :
    6 * 10^37 * s^53 * log s ≤ p.κ*p.B := by
  have h := (mul_le_mul_of_nonneg_right p.output_lower
    (mul_nonneg (pow_nonneg p.sp.le 3) (log_nonneg p.length))).trans wire
  have b : 2 * 10^31 * s^48 * log s ≤ p.B := by
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg p.sp.le 36),
      mul_le_mul_of_nonneg_right p.off_sq p.b_pos.le,p.b_pos]
  linarith only [mul_le_mul_of_nonneg_right p.kappa_lower p.b_pos.le,
    mul_le_mul_of_nonneg_left b (pow_nonneg p.sp.le 5),
    mul_nonneg (pow_nonneg p.sp.le 53) (log_nonneg p.length)]

#print axioms packet_floor
#print axioms logarithmic_floor

end Prices
end ABCHeight.PriceFloor
