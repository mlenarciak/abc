module

/- Adapted from the finite summation-by-parts argument of openai/math,
   revision 0a7d702, Apache-2.0. The order of the Laplace transform may grow. -/
public import GeometricBox
public import SeparateEnergy
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Count.Sharp Finset Real
open Finsupp (weight single)

private lemma neg_rate {s D j d R : ℝ} {k : ℝ} (hk : 0 < k) (hs : 0 < s) (hD : 0 < D)
    (hj0 : 0 < j) (hj : 1 ≤ j*d) (hd : 1 ≤ d) (hR : 0 < R) (hRD : R ≤ D/8)
    (hsmall : (j+k)*d/R ≤ 1/(8*s)) :
    (j+k) * ((1-exp (-(j*d/R))) + exp (-(j*d/R)) * (s*D)⁻¹) ≤
      j * exp (1/(4*s)) * (1-exp (-(j*d/R))*exp (-(k*d/R))) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let a := (j+k)*d/R
  have ha : 0 < a := by unfold a; positivity
  have hq : exp (-(j*d/R)) ≤ 1 := exp_le_one_iff.mpr (by simp; positivity)
  have he : (s*D)⁻¹ ≤ (j*d/R) * (1/(8*s)) := by
    have h₂ : 8*R ≤ j*d*D := (show 8*R ≤ D by linarith only [hRD]).trans (le_mul_of_one_le_left hD.le hj)
    field_simp
    linarith
  have hu : (1-exp (-(j*d/R))) + exp (-(j*d/R)) * (s*D)⁻¹ ≤
      j*d/R * exp (1/(8*s)) := by
    have h₁ := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (s*D)⁻¹)
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (1/(8*s))) (by positivity : 0 ≤ j*d/R)
    linarith only [h₁,h₂,he,add_one_le_exp (-(j*d/R))]
  rw [← exp_add, show -(j*d/R)+-(k*d/R) = -a by unfold a; ring]
  have h₃ : a ≤ exp (1/(8*s)) * (1-exp (-a)) := by
    calc
      _ ≤ exp a * (1-exp (-a)) := by
        rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero]
        linarith only [add_one_le_exp a]
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hsmall)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))
  calc
    _ ≤ (j+k) * (j*d/R * exp (1/(8*s))) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = j * exp (1/(8*s)) * a := by unfold a; ring
    _ ≤ j * exp (1/(8*s)) * (exp (1/(8*s)) * (1-exp (-a))) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by rw [← mul_assoc, mul_assoc j,← exp_add,show 1/(8*s)+1/(8*s)=1/(4*s) by ring]

private lemma neg_step {s D j d R y n : ℝ} {k : ℝ} (hk : 0 < k) (hs : 0 < s) (hD : 0 < D)
    (hj0 : 0 < j) (hj : 1 ≤ j*d) (hd : 1 ≤ d) (hR : 0 < R) (hRD : R ≤ D/8)
    (hsmall : (j+k)*d/R ≤ 1/(8*s)) (hn : 0 ≤ n) :
    let q := exp (-(j*d/R))
    let g (t : ℝ) := exp (-(k*(y+t*d)/R)) - exp (-(k*y/R)) +
      (t*(s*D)⁻¹)*exp (-(k*y/R))
    ((j+k)*exp (-(k*(y+n*d)/R)) - j*exp (1/(4*s))*exp (-(k*y/R))) *
        (1-q*exp (-(k*d/R))) ≤
      (j+k)*(g n - q*g (n+1)) := by
  let q := exp (-(j*d/R))
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hq : q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h := neg_rate hk hs hD hj0 hj hd hR hRD hsmall
  have ha : -(k*(y+(n+1)*d)/R) = -(k*(y+n*d)/R) + -(k*d/R) := by ring
  dsimp only
  rw [ha,exp_add]
  unfold q at hq
  linear_combination exp (-(k*y/R)) * h +
    ((j+k)*n*(s*D)⁻¹*exp (-(k*y/R))) * hq


section
variable {σ : Type*} [DecidableEq σ] {N : σ →₀ ℕ} {a : σ → ℝ}
    {s D j d R : ℝ}

public lemma peel_neg (i : σ) {k : ℝ} (hk : 0 < k) (hs : 0 < s) (hD : 0 < D)
    (hj0 : 0 < j) (hj : 1 ≤ j*d) (hd : 1 ≤ d) (hR : 0 < R) (hRD : R ≤ D/8)
    (hsmall : (j+k)*d/R ≤ 1/(8*s)) (hi : a i = j*d) (hN : (N i : ℝ) = s*D)
    (y : (σ →₀ ℕ) → ℝ) (hy : ∀ x, y (x + single i 1) = y x) :
    (j+k) * (∑ x ∈ Iic N, mass a R x * exp (-(k*(y x+x i*d)/R))) ≤
      j*exp (1/(4*s)) * (∑ x ∈ Iic N, mass a R x * exp (-(k*y x/R))) := by
  let q := exp (-(j*d/R))
  let g (x : σ →₀ ℕ) := mass a R x * (exp (-(k*(y x + x i*d)/R)) - exp (-(k*y x/R)) +
      (x i*(s*D)⁻¹)*exp (-(k*y x/R)))
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hq : 0 < 1-q*exp (-(k*d/R)) := by
    unfold q
    rw [← exp_add]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (add_neg (neg_neg_of_pos (by positivity))
      (neg_neg_of_pos (by positivity))))
  have hg := flux (N:=N) i g (fun x hx => by simp [g,hx]) (fun x hx => by
    have hu : 1 ≤ (x i:ℝ)*(s*D)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity),← hN]
      exact Nat.cast_le.mpr hx.le
    apply mul_nonneg (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right hu (exp_pos (-(k*y x/R))).le,
      exp_pos (-(k*(y x + x i*d)/R))])
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ hq
  rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
  have hsum : ∑ x ∈ Iic N, (j+k)*(g x - g (x+single i 1)) ≤ 0 := by
    rw [← mul_sum, sum_sub_distrib]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hg)
  refine le_trans ?_ hsum
  refine sum_le_sum fun x _ => ?_
  have step : mass a R (x + single i 1) = mass a R x * q := by
    simp [q, mass, Finsupp.weight_single, hi, ← exp_add, add_div, add_comm]
  unfold g
  rw [step,hy,Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one]
  unfold q
  have hμ : 0 < mass a R x := exp_pos _
  have hn := neg_step (n:=(x i:ℝ)) (y:=y x) hk hs hD hj0 hj hd hR hRD hsmall (Nat.cast_nonneg _)
  dsimp only at hn
  linear_combination mass a R x * hn

end


/-- Laplace transform of any positive integral order for the lower tail on the finite geometric box.
A linear boundary term compensates for truncating each geometric row. -/
public theorem laplace {s p D k : ℕ} {R θ : ℝ} (hk : 0 < k) (hp : 0 < p) (hs : 2 ≤ s)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hlo : ∀ i : Slot s, 0 < i.2.val → 1 ≤ energy' p θ i)
    (hR : 0 < R) (hRD : R ≤ D/8)
    (hmesh : ((s:ℝ)+k)*(p:ℝ)^(s-1)/R ≤ 1/(8*s)) :
    (s:ℝ)^k * (∑ x ∈ Iic (box s D), mass (energy' p θ) R x * exp (-(k*weight (xWt p) x/R))) ≤
      (Nat.factorial k:ℝ) * exp (1/4) * (∑ x ∈ Iic (box s D), mass (energy' p θ) R x) := by
  let Z := Iic (box s D)
  let A (j : ℕ) := ∑ x ∈ Z, mass (energy' p θ) R x * exp (-(k*remainder p j x / R))
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD' : 0 < (D:ℝ) := by linarith only [hR,hRD]
  have hp' : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
  have h (j : ℕ) (hj : j < s) :
      ((j+1).ascFactorial k : ℝ) * A 0 ≤
        (Nat.factorial k:ℝ) * exp (j * (1/(4*s))) * A j := by
    induction j with
    | zero => simp [Nat.one_ascFactorial]
    | succ j ih =>
      let i : Slot s := (0,⟨j+1,hj⟩)
      have hd : 1 ≤ (p:ℝ)^(j+1) := one_le_pow₀ hp'
      have ej : 1 ≤ ((j:ℝ)+1) := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
      have hN : ((box s D) i : ℝ) = s * (D:ℝ) := by simp [i,box_apply]
      let z := rate θ (j+1)
      have hz : z ≤ (j:ℝ)+1 := by simpa [z] using rate_le hθ (j+1)
      have hz' : 0 < z := rate_pos hθ' (Nat.succ_pos j)
      have he : energy' p θ i = z*(p:ℝ)^(j+1) := rfl
      have hh : 1 ≤ z*(p:ℝ)^(j+1) :=
        hlo i (Nat.succ_pos j)
      have hsmall : ((j:ℝ)+1+k)*(p:ℝ)^(j+1)/R ≤ 1/(8*s) := by
        refine le_trans (div_le_div_of_nonneg_right ?_ hR.le) hmesh
        have hj' : (j:ℝ)+1+1 ≤ s := by exact_mod_cast hj
        exact mul_le_mul (by linarith only [hj']) (pow_le_pow_right₀ hp' (by omega))
          (by positivity) (by positivity)
      have hsm : (z+k)*(p:ℝ)^(j+1)/R ≤ 1/(8*s) := by
        refine le_trans (div_le_div_of_nonneg_right ?_ hR.le) hsmall
        exact mul_le_mul_of_nonneg_right (by linarith only [hz]) (by positivity)
      have hpeel := peel_neg i (Nat.cast_pos.mpr hk) hs' hD' hz' hh hd hR hRD hsm he hN
        (remainder p (j+1)) (rem_fixed hj)
      have hstep : ((j:ℝ)+1+k) * A j ≤ ((j:ℝ)+1)*exp (1/(4*s)) * A (j+1) := by
        have hpp : (z+k)*A j ≤ z*exp (1/(4*s))*A (j+1) := by
          simpa only [A,rem_split hj] using hpeel
        have hpos : 0 ≤ A j := sum_nonneg fun _ _ => by unfold mass; positivity
        apply le_of_mul_le_mul_left _ hz'
        linear_combination ((j:ℝ)+1)*hpp + (k*A j)*hz
      have rec' : ((j:ℝ)+1) * ((j+1+1).ascFactorial k : ℝ) =
          ((j:ℝ)+1+k) * ((j+1).ascFactorial k : ℝ) := by
        exact_mod_cast Nat.succ_ascFactorial (j+1) k
      rw [Nat.cast_succ,add_mul (j:ℝ) 1 (1/(4*s)),one_mul,exp_add]
      apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ej)
      rw [← mul_assoc,rec']
      linear_combination ((j:ℝ)+1+k) * ih (by omega) +
        ((Nat.factorial k:ℝ) * exp ((j:ℝ)*(1/(4*s)))) * hstep
  have e0 : A 0 =
      ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * exp (-(k*weight (xWt p) x/R)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [rem_zero x hx]
  have e1 : A (s-1) = ∑ x ∈ Iic (box s D), mass (energy' p θ) R x := by
    simp [A,Z,rem_end hs]
  have ha := h (s-1) (by omega)
  rw [e0,e1] at ha
  have hc : ((s-1:ℕ):ℝ)+1 = s := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ s)
  have hb : (s:ℝ)^k ≤ ((s-1+1).ascFactorial k : ℝ) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    exact_mod_cast Nat.pow_succ_le_ascFactorial s k
  have hlo := mul_le_mul_of_nonneg_right hb (show 0 ≤ A 0 from
    sum_nonneg fun _ _ => by unfold mass; positivity)
  rw [e0] at hlo
  refine hlo.trans (ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    (sum_nonneg fun _ _ => (exp_pos _).le)))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 4*(s:ℝ))]
  linarith only [hc]

end ABCHeight.Separate
