module

/- Adapted from OpenAI's openai/math, revision 0a7d702, Apache-2.0.
   The final product comparison uses ABC/Transport/BoxBoundary.lean.
   We sum the actual superdiagonal numbers before taking logarithms. -/

public import OAI.NumberTheory.ABC.Transport.BoxBoundary
import OAI.NumberTheory.ABC.Decoder.Root
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OAI.NumberTheory.ABC.DigitTransport

open Real Decoder Transport Transport.BoxAux Finset

private lemma tri_ext {a b c d e f : ℕ} (h : {a,b,c} = ({d,e,f} : Finset ℕ))
    (ha : a < b) (hb : b < c) (hd : d < e) (he : e < f) :
    a = d ∧ b = e ∧ c = f := by
  have ha' : a ∈ ({d,e,f} : Finset ℕ) := by rw [← h]; simp
  have hd' : d ∈ ({a,b,c} : Finset ℕ) := by rw [h]; simp
  have hc' : c ∈ ({d,e,f} : Finset ℕ) := by rw [← h]; simp
  have hf' : f ∈ ({a,b,c} : Finset ℕ) := by rw [h]; simp
  have hb' : b ∈ ({d,e,f} : Finset ℕ) := by rw [← h]; simp
  simp only [mem_insert,mem_singleton] at ha' hd' hc' hf' hb'
  omega

/-- Each slot occupies a distinct three-element subset of [0,s+1]. -/
public theorem root_sum (s : ℕ) : ∑ r : Root s, r.step ≤ (s+2).choose 3 := by
  let f : (Σ r : Root s, Fin r.step) → ↥(powersetCard 3 (range (s+2))) :=
    fun ⟨r,k⟩ => ⟨{r.i.val, r.i.val + k.val + 1, r.j.val + 1}, by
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
  have hf : Function.Injective f := by
    rintro ⟨r,k⟩ ⟨u,l⟩ h
    have hk := k.isLt
    have hl := l.isLt
    unfold Root.step at hk hl
    have hm := congrArg Subtype.val h
    change ({r.i.val,r.i.val + k.val + 1,r.j.val + 1} : Finset ℕ) =
      {u.i.val,u.i.val + l.val + 1,u.j.val + 1} at hm
    obtain ⟨hi,hm',hj⟩ := tri_ext hm (by omega) (by omega) (by omega) (by omega)
    have hu : r = u := Root.ext (Fin.ext hi) (Fin.ext (by omega))
    subst u
    rw [show k = l from Fin.ext (by omega)]
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,card_powersetCard,card_range]
    using Fintype.card_le_of_injective f hf

private lemma sum_real (s : ℕ) :
    6 * (∑ r : Root s, (r.step:ℝ)) ≤ s * ((s:ℝ)+1) * ((s:ℝ)+2) := by
  have h := (Nat.mul_le_mul_left 6 (root_sum s)).trans_eq
    ((Nat.descFactorial_eq_factorial_mul_choose (s+2) 3).symm)
  norm_num [Nat.descFactorial] at h
  rw [mul_assoc (s:ℝ)]
  exact_mod_cast h

public theorem box_budget {s : ℕ} {L : ℝ} (hs : 1000 ≤ s) (hL : (s:ℝ)^4 ≤ L) :
    log (Fintype.card (Box s L)) ≤ 4 * (s:ℝ)^3 * L / 23 := by
  have sc := Scales.of_ge hs hL
  have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr Box.equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ r : Root s, exp (1 + r.step * L) :=
      Finset.prod_le_prod₀ (by intros; positivity)
        (fun r _ => ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) sc.L_nonneg))
    _ ≤ _ := by
      rw [← Real.exp_sum,exp_le_exp, Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have h : (Fintype.card (Root s):ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast Root.card_le s
      have b : (s:ℝ)^2 + (∑ r : Root s, (r.step:ℝ)) ≤ 4 * (s:ℝ)^3 / 23 := by
        have S : 1000 ≤ (s:ℝ) := by exact_mod_cast hs
        linarith only [sum_real s, mul_le_mul_of_nonneg_right S (sq_nonneg (s:ℝ)),
          le_self_pow₀ (show 1 ≤ (s:ℝ) by linarith only [S]) (by decide : 2 ≠ 0)]
      linarith only [mul_le_mul_of_nonneg_right b sc.L_nonneg,h,
        mul_le_mul_of_nonneg_left sc.L_one (sq_nonneg (s:ℝ))]

public theorem packet_log {S : ℝ} (hs : 10^10 ≤ S) : 10 * log S ≤ S / 25000000 := by
  have hS : 0 < S := by linarith
  have ten : log 10 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_one] at he
    exact le_trans (by norm_num) he
  have h := log_le_sub_one_of_pos (show 0 < S / 10^10 by positivity)
  rw [log_div hS.ne' (by norm_num),log_pow, Nat.cast_ofNat] at h
  linarith only [h,ten,hs]

end OAI.NumberTheory.ABC.DigitTransport
