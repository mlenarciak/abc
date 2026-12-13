module
public import MaximumLaw
import all MaximumLaw
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Reverse

open OAI.NumberTheory.ABC.Witt Sharp Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R : ℝ}

open OAI.NumberTheory.ABC.Count.Maximum

/-- Lower-tail comparison with one full rounding step on each spacing. -/
lemma spacing (j : ℕ) (u q : ℝ) (hu : 0 ≤ u) (hq : 0 < q) (hq' : q ≤ 1) :
    (1-q^(j+2)) * max (1-u) 0 ^ (j+1) +
      q^(j+2) * max (1-u) 0 ^ (j+2) ≤ max (1-q*u) 0 ^ (j+2) := by
  by_cases hx : 1 ≤ u
  · rw [max_eq_right (sub_nonpos.mpr hx), zero_pow (Nat.succ_ne_zero _),
        zero_pow (Nat.succ_ne_zero _),mul_zero,mul_zero,zero_add]
    positivity
  have ht := le_of_not_ge hx
  have hh : q*u ≤ 1 := (mul_le_of_le_one_left hu hq').trans ht
  rw [max_eq_left (sub_nonneg.mpr ht),max_eq_left (sub_nonneg.mpr hh)]
  have he := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) (j+2)
  rw [show 1+(q-1)=q by ring] at he
  have h₁ := mul_le_mul_of_nonneg_right he (mul_nonneg hu (pow_nonneg (sub_nonneg.mpr ht) (j+1)))
  have h₂ := pow_add_mul_le_add_pow (sub_nonneg.mpr ht)
    (show 0 ≤ 2*(1-u)+(1-q)*u from add_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ht))
      (mul_nonneg (sub_nonneg.mpr hq') hu)) (j+2)
  rw [show 1-u+(1-q)*u=1-q*u by ring, show j+2-1=j+1 by omega] at h₂
  rw [pow_succ (1-u) (j+1)]
  rw [pow_succ (1-u) (j+1)] at h₂
  push_cast at h₁ h₂
  linarith only [h₁,h₂]

lemma step (hR : 0 < R) (j : ℕ) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    tail (j+2) R (u-d) ≤
    (1-exp (-(((j:ℝ)+2)*d/R))) * tail (j+1) R u +
     exp (-(((j:ℝ)+2)*d/R)) * tail (j+2) R u := by
  let q := exp (-(d/R))
  have hq : 0 < q := exp_pos _
  have hq' : q ≤ 1 := exp_le_one_iff.mpr (by simp; positivity)
  have he : exp (-(((j:ℝ)+2)*d/R)) = q^(j+2) := by
    unfold q
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  have he' : exp ((u-d)/R) = q*exp (u/R) := by
    unfold q
    rw [← exp_add]
    congr 1
    ring
  unfold tail
  rw [he,he']
  linarith only [spacing j (exp (u/R)) q (exp_pos _).le hq hq']

lemma first (hR : 0 < R) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    tail 1 R (u-d) ≤ (1-exp (-(d/R))) * (if 0 ≤ u then 1 else 0) +
      exp (-(d/R)) * tail 1 R u := by
  have hh (t : ℝ) (ht : t ≤ 0) : tail 1 R t = exp (t/R) := by
    have h := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ht hR.le)
    rw [tail,max_eq_left (sub_nonneg.mpr h),pow_one,sub_sub_cancel]
  by_cases hu : 0 ≤ u
  · have h := one_le_exp (div_nonneg hu hR.le)
    rw [ite_eq_left hu,show tail 1 R u = 1 by rw [tail,max_eq_right (sub_nonpos.mpr h),
      pow_one,sub_zero]]
    unfold tail
    linarith only [pow_nonneg (le_max_right (1-exp ((u-d)/R)) (0:ℝ)) 1]
  have hu' := le_of_not_ge hu
  rw [ite_eq_right hu,hh _ hu',hh _ (sub_nonpos.mpr (hu'.trans hd)),
    mul_zero,zero_add,← exp_add]
  exact le_of_eq (by congr 1;ring)

section

variable {σ : Type*} [DecidableEq σ] {N : σ →₀ ℕ} {a : σ → ℝ} {d α η : ℝ}

/-- The linear correction controls the sign at the upper face of the finite box. -/
lemma reverse_peel (i : σ) (hR : 0 < R) (he : 0 < a i)
    (hα : 0 ≤ α) (hN : 1 ≤ N i * α)
    (hη : exp (-(a i / R))*α ≤ (1-exp (-(a i / R)))*η)
    (y : (σ →₀ ℕ) → ℝ) (hy : ∀ x, y (x + Finsupp.single i 1) = y x)
    (f F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (h : ∀ u, F u ≤ (1 - exp (-(a i / R))) * f u +
        exp (-(a i / R)) * F (u+d)) :
    ∑ x ∈ Iic N, mass a R x * (F (y x) - η) ≤
      ∑ x ∈ Iic N, mass a R x * f (y x + x i * d) := by
  let q := exp (-(a i / R))
  have hq : 0 < 1 - q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos he hR)))
  let g (x : σ →₀ ℕ) := mass a R x * (F (y x) - F (y x + x i * d) + x i * α)
  have hg := flux (N:=N) i g (fun x hx => by simp [g, hx])
    (fun x hx => by
      apply mul_nonneg (exp_pos _).le
      linarith only [(hF (y x)).1, (hF (y x + x i * d)).2,hN,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx.le) hα])
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hq
  rw [← sum_sub_distrib, mul_sum]
  refine le_trans (b := ∑ x ∈ Iic N, (g x - g (x + Finsupp.single i 1))) ?_
    (by rw [sum_sub_distrib]; exact sub_nonpos.mpr hg)
  refine sum_le_sum fun x _ => ?_
  have step : mass a R (x + Finsupp.single i 1) = mass a R x * q := by
    simp [q, mass, Finsupp.weight_single, ← exp_add, add_div, add_comm]
  unfold g
  rw [step,hy,Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul,← add_assoc]
  have hx : 0 < mass a R x := exp_pos _
  have hx' : 0 ≤ (x i:ℝ)*α := mul_nonneg (Nat.cast_nonneg _) hα
  have hh := mul_nonneg hq.le hx'
  unfold q at hh ⊢
  linear_combination mass a R x * h (y x + x i * d) + mass a R x * hη +
    mass a R x * hh

end

lemma env_range (j : ℕ) (u : ℝ) : 0 ≤ tail j R u ∧ tail j R u ≤ 1 := by
  have ha : 0 ≤ max (1-exp (u/R)) 0 := le_max_right ..
  have hb : max (1-exp (u/R)) 0 ≤ 1 :=
    max_le (by linarith only [exp_pos (u/R)]) zero_le_one
  exact ⟨sub_nonneg.mpr (pow_le_one₀ ha hb),sub_le_self _ (pow_nonneg ha j)⟩

def toll (s j : ℕ) : ℝ := ((1/(j:ℝ))-(1/(j+1:ℝ)))/s

lemma cover (hR : 0 < R) (hD : R ≤ D) (hs : 2 ≤ s)
    (hp : 2 ≤ p) {j : ℕ} (hj : 0 < j) (hjs : j < s) :
    let i : Slot s := (0,⟨j,hjs⟩)
    exp (-(energy p i/R))*(1/((s:ℝ)*D)) ≤
      (1-exp (-(energy p i/R)))*toll s j := by
  intro i
  have hj' : 0 < (j:ℝ) := by positivity
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < (D:ℝ) := hR.trans_le hD
  have ht : toll s j = 1/((s:ℝ)*j*(j+1:ℝ)) := by unfold toll;field_simp;ring
  have hh : (j:ℝ)+1 ≤ (p:ℝ)^j := by
    exact_mod_cast (show j+1 ≤ p^j from Nat.lt_pow_self hp)
  have hb : (s:ℝ)*j*(j+1:ℝ)*R ≤ energy p i*(s*D:ℝ) := by
    have he : energy p i = (j:ℝ)*p^j := by simp [energy,wt,i]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hh hD hR.le (by positivity))
      (show 0 ≤ (s:ℝ)*j by positivity)]
  have he : 1/((s:ℝ)*D) ≤ energy p i/R*toll s j := by
    rw [ht]
    field_simp
    apply le_of_mul_le_mul_left _ hs'
    linarith only [hb]
  have ht' : 0 ≤ toll s j := by rw [ht]; positivity
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (energy p i/R)) ht'
  have hu := mul_le_mul_of_nonneg_left h (exp_pos (-(energy p i/R))).le
  rw [← mul_assoc,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left he (exp_pos (-(energy p i/R))).le]

lemma peel_slot (hR : 0 < R) (hD : R ≤ D) (hs : 2 ≤ s)
    (hp : 2 ≤ p) {j : ℕ} (hj : 0 < j) (hjs : j < s)
    (v : ℝ) (f : ℝ → ℝ)
    (h : ∀ u, tail j R (u-(p:ℝ)^j) ≤
      (1-exp (-((j:ℝ)*p^j/R)))*f u +
      exp (-((j:ℝ)*p^j/R))*tail j R u) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      (tail j R (remainder p j x-v-(p:ℝ)^j) - toll s j) ≤
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      f (remainder p j x-v+x (0,⟨j,hjs⟩)*(p:ℝ)^j) := by
  let i : Slot s := (0,⟨j,hjs⟩)
  have he : energy p i = (j:ℝ)*p^j := by simp [energy,wt,i]
  have hh : 0 < energy p i := by rw [he]; positivity
  have hd : 0 < (D:ℝ) := hR.trans_le hD
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : 1 ≤ (box s D i:ℝ)*(1/((s:ℝ)*D)) := by
    rw [box_apply,ite_eq_right (show i.2.val ≠ 0 from hj.ne'),Nat.cast_mul]
    exact le_of_eq (by field_simp)
  refine reverse_peel i hR hh (by positivity) hN (cover hR hD hs hp hj hjs)
    (fun x => remainder p j x-v) (fun x => by rw [rem_fixed hjs]) f
    (fun t => tail j R (t-(p:ℝ)^j)) (fun _ => env_range ..) ?_
  intro u
  rw [he,add_sub_cancel_right]
  exact h u

/-- Lower tail counterpart to Maximum.maximum. Shifting by the full mesh
and losing 1/s covers both discretization and the boundary of the box. -/
public theorem lower (hp : 2 ≤ p) (hR : 0 < R) (hD : R ≤ D) (hs : 2 ≤ s) (A : ℝ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      (tail (s-1) R (-A - s*(p:ℝ)^(s-1)) - 1/(s:ℝ)) ≤
    ∑ x ∈ Iic (box s D), mass (energy p) R x * (if A ≤ weight (xWt p) x then 1 else 0) := by
  let Z := Iic (box s D)
  let μx : Exps s → ℝ := mass (energy p) R
  let P := (p:ℝ)^(s-1)
  let ρ (j : ℕ) := (1-1/(j+1:ℝ))/s
  have hP (j : ℕ) (hj : j < s) : (p:ℝ)^j ≤ P :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
  have hμ : ∀ x : Exps s, 0 ≤ μx x := fun _ => (exp_pos _).le
  have h (j : ℕ) (hj : 1 ≤ j) (hjs : j < s) :
      ∑ x ∈ Z, μx x * (tail j R (remainder p j x - A - j*P) - ρ j) ≤
        ∑ x ∈ Z, μx x * (if A ≤ weight (xWt p) x then 1 else 0) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hpeel := peel_slot hR hD hs hp (by decide : 0 < 1) hjs A
        (fun u => if 0 ≤ u then 1 else 0) (by
          intro u; rw [Nat.cast_one,one_mul]; exact first hR (by positivity) u)
      refine le_trans ?_ (hpeel.trans ?_)
      · refine sum_le_sum fun x _ => ?_
        apply mul_le_mul_of_nonneg_left _ (hμ x)
        rw [show ρ 1=toll s 1 by simp [ρ,toll],Nat.cast_one,one_mul]
        exact sub_le_sub_right (tail_mono hR 1 (sub_le_sub_left (hP 1 hjs) _)) _
      · refine sum_le_sum fun x hx => ?_
        rw [← rem_zero x hx, rem_split (j:=0) hjs]
        simp only [μx, ← add_sub_right_comm, sub_nonneg]
        exact le_rfl
    | succ j hj ih =>
      have hpeel := peel_slot hR hD hs hp (show 0 < j+1 by omega) hjs
        (A + j*P) (tail j R) (by
          intro u
          obtain ⟨l,rfl⟩ : ∃ l, j=l+1 := ⟨j-1,by omega⟩
          rw [show ((l+1+1:ℕ):ℝ)=(l:ℝ)+2 by push_cast;ring]
          exact step hR l (by positivity) u)
      have hh := sub_le_sub_right hpeel (∑ x ∈ Z, μx x * ρ j)
      rw [← sum_sub_distrib,← sum_sub_distrib] at hh
      refine le_trans ?_ (hh.trans (le_trans ?_ (ih (by omega))))
      · refine sum_le_sum fun x _ => ?_
        change μx x*_ ≤ μx x*_ - μx x*_
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (hμ x)
        rw [sub_sub _ (toll s (j+1)) (ρ j),show ρ (j+1)=toll s (j+1)+ρ j by
          unfold ρ toll;rw [Nat.cast_succ];ring]
        apply sub_le_sub_right
        apply tail_mono hR
        rw [Nat.cast_succ]
        linarith only [hP (j+1) hjs]
      · refine sum_le_sum fun x _ => ?_
        change μx x*_ - μx x*_ ≤ μx x*_
        rw [← mul_sub,rem_split hjs]
        apply le_of_eq
        congr 3
        ring
  refine le_trans ?_ (h (s-1) (by omega) (by omega))
  refine sum_le_sum fun x _ => ?_
  rw [rem_end hs,zero_sub]
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  apply sub_le_sub
  · apply tail_mono hR
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (show 0 ≤ P by unfold P;positivity)) _
  · unfold ρ
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

#print axioms lower
end OAI.NumberTheory.ABC.Count.Reverse
