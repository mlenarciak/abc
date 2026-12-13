module

public import QuadLine
public import QuadRates
public import AsymRestore
import all AsymRestore
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Vanishing ABC.Count Filter

private lemma margins {s T : ℕ} {u : ℝ} (hu : u = 1/(s:ℝ))
    (hs : 10^16 ≤ s) (hT : s^3 ≤ T) :
    4 < (s:ℝ) ∧ 322*(s:ℝ) ≤ T ∧ 2048*(s:ℝ) ≤ u*T := by
  have hs₀ : (10:ℝ)^16 ≤ s := by exact_mod_cast hs
  have hs' : 0 < (s:ℝ) := by linarith
  have ht : (s:ℝ)^3 ≤ T := by exact_mod_cast hT
  have h₁ := mul_le_mul_of_nonneg_right hs₀ (sq_nonneg (s:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hs₀ hs'.le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hu, one_div, inv_mul_eq_div, le_div_iff₀ hs']
  linarith

/-- Restore the three prescribed vanishing orders at a common nonzero target. -/
public theorem line_input (count : CountInput) : LineInput := by
  intro s T k _ u t α hu hM hk₁ hk₂ hα hθ hT
  obtain ⟨hlog,hbound,_⟩ := order_bounds hM hk₁ hk₂
  have hk : 0 < (k:ℝ) := by linarith
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ₁ : 4*u ≤ t := by
    rw [hu,hθ]
    have hlg : 1 ≤ Real.log k := by
      rw [Real.le_log_iff_exp_le hk]
      linarith only [Real.exp_one_lt_d9,hlog,hk₂]
    field_simp
    linarith only [hbound,mul_le_mul_of_nonneg_right hlg hs.le,
      mul_le_mul_of_nonneg_right (show 4 ≤ (k:ℝ) by linarith only [hlog,hk₂]) hk.le]
  have hα₁ : α ≤ 1/6 := by
    rw [hα]
    exact sub_le_self _ (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  have ht : s^3 ≤ T := by omega
  obtain ⟨hs₁, ht₁, ht₂⟩ := margins hu hM ht
  have hu₀ : 0 ≤ u := by rw [hu]; positivity
  have span : ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p :=
    (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
      (fun _ h => Span.identity h)
  filter_upwards [span,eventually_ge_atTop (2*k)] with p hp hkp
  intro _ K _ _ _ c hcomp hc x y hy ha
  let Q : ℝ := (p:ℝ)^(s-1)
  have hp₀ : 0 < p := (Fact.out (p := p.Prime)).pos
  have hQ : 0 < Q := by unfold Q; positivity
  let D : ℝ := T * Q
  have hD : 0 < D := mul_pos (by linarith only [ht₁, hs₁]) hQ
  have htstar : 13*t/12 = Real.log k/(6*(k:ℝ)) := by rw [hθ];ring
  obtain ⟨f, hf, hdeg, horders⟩ := count (D := D) rfl hu hM hk₁ hk₂ hα htstar ht hkp c hcomp
  have ht₀ : 0 < t := by
    have : 0 < u := by
      rw [hu]
      have : 0 < s := by omega
      positivity
    linarith only [this,hθ₁]
  let A (i : Fin 3) := (if i = 2 then α else 1/2-u)*D
  let B (i : Fin 3) := (if i = 2 then 13*t/12+1/14 else 1/2-2*u)*D
  let C (i : Fin 3) := (if i = 2 then 13*t/12+1/7 else 1)*D
  have hC : ∀ i, 0 < C i := by
    intro i
    unfold C
    split <;> positivity
  have hstart : ∀ i, Low (xWt p) (A i) (pull (c i) f) ∧
      ∀ e : ℕ, 0 < e → e < p → Low xBase (B i*e-C i) (powX p e (pull (c i) f)) := by
    intro i
    refine ⟨(horders i).1, ?_⟩
    intro e he _
    apply ((horders i).2 e he).mono
    unfold B C
    split <;> exact le_of_eq (by ring)
  obtain ⟨g, hg, hgorder, heval⟩ := OAI.NumberTheory.ABC.Effective.Line.Asym.restore_affine
    hp hs₁ hc ![x,y] hy ha hf hdeg A B C hC hstart
  refine ⟨g, hg, ?_, heval⟩
  intro i
  constructor
  · apply (hgorder i).1.mono
    unfold A D
    change (if i = 2 then α-u else 1/2-2*u) * (↑(T+2 : ℕ)*Q) ≤
      (if i = 2 then α else 1/2-u)*(T*Q) - 5*Q
    push_cast
    split <;> linarith only [mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ u*T by linarith) hQ.le,
        mul_nonneg hu₀ hQ.le,hQ,mul_le_mul_of_nonneg_right hα₁ hQ.le]
  · intro e he hep
    by_cases hi : i = 2
    · by_cases he₁ : e = 1
      · rw [ite_eq_left hi, he₁, Nat.cast_one, sub_self, zero_mul, zero_add]
        have hθ₂ : t ≤ 1/56 := by
          rw [hθ,div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hk, log_limit ((min_log (show (10:ℝ)^16 ≤ s by exact_mod_cast hM)).trans hk₂)]
        apply Low.mono (Low.any xBase_nonneg)
        have hτ' : 0 ≤ 1/14 - t/2 := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hτ')
          (by positivity)
      apply ((hgorder i).2 e he hep).mono
      unfold B C D
      simp only [ite_eq_left hi, Nat.cast_add, Nat.cast_ofNat]
      have he₂ : (2:ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
      have hb : 20*(s:ℝ) ≤ t*(T/12-2) := by
        have h₁ : 0 ≤ (T:ℝ)/12-2 := by linarith
        have h₂ : (T:ℝ) ≤ 24*((T:ℝ)/12-2) := by linarith
        linarith only [ht₂,mul_le_mul_of_nonneg_left h₂ hu₀,mul_le_mul_of_nonneg_right hθ₁ h₁]
      have ht₃ : ((e:ℝ)-1)*t*(T/12-2:ℝ) ≥ 10*(e:ℝ)*s := by
        linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (e:ℝ)-1 by linarith only [he₂]),
          mul_le_mul_of_nonneg_right he₂ (Nat.cast_nonneg s)]
      change _ * (_ * Q) ≤ _ - 5*e*s*Q
      have hExtra : 0 ≤ (t*((T:ℝ)+2)/2-1/7)*Q :=
        mul_nonneg (by linarith only [hb,ht₀,hs₁]) hQ.le
      linarith only [mul_le_mul_of_nonneg_right ht₃ hQ.le,
        mul_nonneg (sub_nonneg.mpr he₂) hExtra,(show 0 ≤ (e:ℝ)*s*Q by positivity)]
    · apply ((hgorder i).2 e he hep).mono
      unfold B C D
      simp only [ite_eq_right hi, Nat.cast_add, Nat.cast_ofNat]
      change _ * (_ * Q) ≤ _ - 5*e*s*Q
      have ht₃ : 5*(s:ℝ)+1 ≤ u*T := by linarith only [ht₂, hs₁]
      have he₀ : 0 ≤ (e:ℝ)*Q := by positivity
      linarith only [mul_le_mul_of_nonneg_right ht₃ he₀, mul_nonneg hu₀ he₀, hQ]

end ABCHeight.Quad
