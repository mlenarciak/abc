module
public import MaximumLaw
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Maximum

open OAI.NumberTheory.ABC.Witt Sharp Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R : ℝ}

theorem cubic (n : ℕ) {x : ℝ} (hz : 0 ≤ x) (hx : x ≤ 1) :
    1 - n*x + n*((n:ℝ)-1)*x^2/2 - n*((n:ℝ)-1)*((n:ℝ)-2)*x^3/6 ≤ (1-x)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2) := by
      by_cases h : n < 2
      · interval_cases n <;> norm_num
      have hh : 2 ≤ (n:ℝ) := by exact_mod_cast (le_of_not_gt h)
      have hh₁ : 0 ≤ (n:ℝ)-1 := by linarith
      have hh₂ : 0 ≤ (n:ℝ)-2 := by linarith
      positivity
    rw [pow_succ (1-x) n,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx),
      mul_nonneg hn (pow_nonneg hz 4)]

/-- A quadratic improvement to the union bound, at moderate upper tails. -/
lemma tail_upper (hs : 10000 ≤ s) (A : ℝ)
    (hu : s * exp (-A/R) ≤ 19/100) :
    tail (s-1) R (-A) ≤ s * exp (-A/R) - 7/15 * (s * exp (-A/R))^2 := by
  have hs' : 10000 ≤ (s:ℝ) := by exact_mod_cast hs
  let z := exp (-A/R)
  have hz : 0 < z := exp_pos _
  have hx : z ≤ 1 := by
    change s * z ≤ 19/100 at hu
    linarith only [hu,hz,mul_le_mul_of_nonneg_right hs' hz.le]
  have h₁ := cubic s hz.le hx
  have h₂ : (1-z)^s ≤ (1-z)^(s-1) :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hx) (by linarith) (Nat.sub_le ..)
  have hh : 0 ≤ (s:ℝ)*((s:ℝ)-1)*z^2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_right hu hh
  have h₄ := mul_le_mul_of_nonneg_right hs' (show 0 ≤ s * z^2 by positivity)
  have h₅ := mul_nonneg hh hz.le
  unfold tail
  rw [max_eq_left (sub_nonneg.mpr hx)]
  change 1-(1-z)^(s-1) ≤ s*z - 7/15*(s*z)^2
  change s*z*((s:ℝ)*((s:ℝ)-1)*z^2) ≤ 19/100*_ at h₃
  linarith only [h₁,h₂,h₃,h₄,h₅,show 0 ≤ s*z^2 by positivity]

@[expose] public def curve (z : ℝ) := z-7/30*z^2

lemma step_curve {A B : ℝ} (hR : 0 < R) (hAB : A ≤ B)
    (hu : s * exp (-A/R) ≤ 19/100) :
    (B-A)*(s*exp (-B/R)-7/15*(s*exp (-B/R))^2) ≤
      R*(curve (s*exp (-A/R))-curve (s*exp (-B/R))) := by
  let a := s*exp (-A/R)
  let b := s*exp (-B/R)
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ b := by unfold b;positivity
  have hba : b ≤ a := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hAB) hR.le)) (Nat.cast_nonneg _)
  have hh : (B-A)/R ≤ sinh ((B-A)/R) := self_le_sinh_iff.mpr (by
    exact div_nonneg (sub_nonneg.mpr hAB) hR.le)
  rw [sinh_eq] at hh
  have h := mul_le_mul_of_nonneg_right hh hb
  have h₁ : exp ((B-A)/R)*b=a := by
    unfold a b
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  have h₂ : exp (-((B-A)/R))*a=b := by
    unfold a b
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  have ht := mul_le_mul_of_nonneg_right h ha
  have ht' : 2*((B-A)/R)*b*a ≤ (a-b)*(a+b) := by
    linarith only [ht,congrArg (·*a) h₁,congrArg (·*b) h₂]
  change a ≤ 19/100 at hu
  by_cases hp : a = 0
  · have hb' : b = 0 := by linarith
    change (B-A)*(b-7/15*b^2) ≤ R*(curve a-curve b)
    rw [hp,hb'];norm_num [curve]
  have ha' := lt_of_le_of_ne ha (Ne.symm hp)
  have hmain := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 1-7/15*b by linarith)
  have hgap := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ 1-7/15*(a+b) by linarith)
  change (B-A)*(b-7/15*b^2) ≤ R*(curve a-curve b)
  rw [← div_le_iff₀' hR,mul_div_right_comm]
  apply le_of_mul_le_mul_right _ ha'
  unfold curve
  linarith only [hmain,hgap]

public lemma mono_curve {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) : curve a ≤ curve b := by
  unfold curve
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1-7/30*(a+b) by linarith)]

/-- Sum the tail envelope across a finite list of strikes. No integral or
approximation to the CDF is required. -/
public theorem calls2 (hp : 0 < p) (hR : 0 < R) (hs : 10000 ≤ s) (A : ℝ)
    (hu : s * exp (-A/R) ≤ 19/100) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x * max (weight (xWt p) x - A) 0 ≤
      ∑ x ∈ Iic (box s D), mass (energy p) R x * (R*curve (s*exp (-A/R))) := by
  let Z := Iic (box s D)
  let μx : Exps s → ℝ := mass (energy p) R
  let U (x : Exps s) := weight (xWt p) x
  let above (t : ℝ) := Z.filter fun x => t < U x
  have hμ : ∀ x : Exps s, 0 ≤ μx x := fun _ => (exp_pos _).le
  have h (S : Finset (Exps s)) (A : ℝ) (ha : above A = S)
      (hu : s * exp (-A/R) ≤ 19/100) :
      ∑ x ∈ Z, μx x * max (U x - A) 0 ≤
        ∑ x ∈ Z, μx x * (R*curve (s*exp (-A/R))) := by
    induction S using Finset.strongInductionOn generalizing A with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨x,hx,hmin⟩ := S.exists_min_image U hS
        let B := U x
        rw [← ha] at hx
        have hAB : A < B := (mem_filter.mp hx).2
        have hSS : above B ⊂ S := by
          rw [← ha]
          refine ⟨fun y hy => ?_,fun h => ?_⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hAB.trans (mem_filter.mp hy).2⟩
          · exact lt_irrefl _ (show B < B from (mem_filter.mp (h hx)).2)
        have huB : s * exp (-B/R) ≤ 19/100 :=
          le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
            (div_le_div_of_nonneg_right (neg_le_neg hAB.le) hR.le)) (Nat.cast_nonneg _)) hu
        have hh := ih (above B) hSS B rfl huB
        have ht := maximum (D:=D) hp hR (by omega : 2 ≤ s) B
        have hh' := add_le_add hh (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hAB.le))
        rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib] at hh'
        refine le_trans ?_ (hh'.trans ?_)
        · refine sum_le_sum fun y hy => ?_
          change μx y * _ ≤ μx y * _ + (B-A)*(μx y * (if B ≤ U y then 1 else 0))
          by_cases h : A < U y
          · have hy' : y ∈ S := ha ▸ (show y ∈ above A from mem_filter.mpr ⟨hy,h⟩)
            have hb : B ≤ U y := hmin y hy'
            rw [max_eq_left (sub_nonneg.mpr h.le),max_eq_left (sub_nonneg.mpr hb),
              ite_eq_left hb]
            exact le_of_eq (by ring)
          · have hb : U y < B := (le_of_not_gt h).trans_lt hAB
            rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),
                max_eq_right (sub_nonpos.mpr hb.le),ite_eq_right (not_le_of_gt hb)]
            simp
        · refine sum_le_sum fun y _ => ?_
          change μx y * _ + (B-A)*(μx y * _) ≤ μx y * _
          rw [mul_left_comm (B-A),← mul_add]
          apply mul_le_mul_of_nonneg_left _ (hμ y)
          linarith only [step_curve hR hAB.le hu,
            mul_le_mul_of_nonneg_left (tail_upper hs B huB) (sub_nonneg.mpr hAB.le)]
      · refine sum_le_sum fun y hy => ?_
        have h : U y ≤ A := le_of_not_gt (fun h => hS ⟨y, ha ▸
          (show y ∈ above A from mem_filter.mpr ⟨hy,h⟩)⟩)
        rw [max_eq_right (sub_nonpos.mpr h)]
        apply mul_le_mul_of_nonneg_left _ (hμ y)
        exact mul_nonneg hR.le (by
          simpa only [curve,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using
            mono_curve (show 0 ≤ s*exp (-A/R) by positivity) (hu.trans (by norm_num)))
  exact h (above A) A rfl hu

#print axioms calls2
end OAI.NumberTheory.ABC.Count.Maximum
