import Mathlib.Tactic

/-!
Numerical and coefficient implications in the proof for arbitrary
power divisors of squarefree exponential polynomial values.
The estimates on polynomial heights are inputs, not axioms.
-/

namespace PowerProgressions

open Finset

variable {ι : Type*}

/-- Equality of the two order contributions, with no irreducibility condition
on the polynomial that is being evaluated. -/
theorem squeeze (P : Finset ι) (w m n : ι → ℝ)
    {r d θ : ℝ}
    (hw : ∀ i ∈ P, 0 < w i) (h : ∀ i ∈ P, d ≤ r*m i+n i)
    (hm : r*(∑ i ∈ P, w i*m i) ≤ (∑ i ∈ P, w i)*d*θ)
    (hn : (∑ i ∈ P, w i*n i) ≤ (∑ i ∈ P, w i)*d*(1-θ)) :
    r*(∑ i ∈ P, w i*m i) = (∑ i ∈ P, w i)*d*θ ∧
    ∀ i ∈ P, r*m i+n i=d := by
  let c := fun i => w i*(r*m i+n i-d)
  have hc : ∀ i ∈ P, 0 ≤ c i :=
    fun i hi => mul_nonneg (hw i hi).le (sub_nonneg.mpr (h i hi))
  have hs : (∑ i ∈ P, c i) = r*(∑ i ∈ P, w i*m i) + (∑ i ∈ P, w i*n i) -
      (∑ i ∈ P, w i)*d := by
    rw [mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    ring
  have hnon := sum_nonneg hc
  constructor
  · linarith
  have hz : (∑ i ∈ P, c i) = 0 := by linarith
  intro i hi
  have he := (sum_eq_zero_iff_of_nonneg hc).mp hz i hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hw i hi).ne')

/-- Sum of the separate orders forces the floor condition on a surviving
coefficient. The weights can be the degrees divided by the root exponent. -/
theorem surviving (P : Finset ι) (w m v : ι → ℝ) {j r : ℕ} {d θ : ℝ}
    (hw : ∀ i ∈ P, 0 ≤ w i) (hwt : 0 < ∑ i ∈ P, w i)
    (hr : 0 < r)
    (hm : (r:ℝ)*(∑ i ∈ P, w i*m i) = (∑ i ∈ P, w i)*d*θ)
    (hh : (r:ℝ)*(∑ i ∈ P, w i*v i) ≤ (∑ i ∈ P, w i)*(d-j)*θ)
    (hv : ∀ i ∈ P, m i - ((j/r : ℕ):ℝ) ≤ v i) :
    (j:ℝ)*θ ≤ (r:ℝ)*((j/r : ℕ):ℝ) := by
  have he := sum_le_sum (s:=P) (fun i hi =>
    mul_le_mul_of_nonneg_left (hv i hi) (hw i hi))
  simp_rw [mul_sub] at he
  rw [sum_sub_distrib,← sum_mul] at he
  apply le_of_mul_le_mul_left _ hwt
  linarith only [hm,hh,mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (r:ℝ))]

def allowed (r : ℕ) (θ : ℝ) (j : ℕ) : Prop :=
  (j:ℝ)*θ ≤ (r:ℝ)*((j/r : ℕ):ℝ)

theorem add_allowed {j k r : ℕ} {θ : ℝ} (hr : 0 < r)
    (hj : allowed r θ j) (hk : allowed r θ k) : allowed r θ (j+k) := by
  have hq : j/r+k/r ≤ (j+k)/r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self j r) (Nat.div_mul_le_self k r)
  have ht : ((j/r : ℕ):ℝ) + ((k/r : ℕ):ℝ) ≤ (((j+k)/r : ℕ):ℝ) := by
    exact_mod_cast hq
  unfold allowed at *
  rw [Nat.cast_add]
  linarith only [hj,hk,mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ r)]

#print axioms squeeze
#print axioms surviving
#print axioms add_allowed

/-- Newton's recurrence transfers the forbidden indices of Q to the
reciprocal power sums. It includes exponents above the degree. -/
theorem reciprocal_trace {F : Type*} [Field F] (c b : ℕ → F) {r : ℕ} {θ : ℝ}
    (hr : 0 < r) (hc : c 0 ≠ 0)
    (hs : ∀ j, c j ≠ 0 → allowed r θ j)
    (hrec : ∀ n, 0 < n →
      c 0 * b n + (∑ j ∈ Ico 1 n, c j * b (n-j)) = -(n:F) * c n) :
    ∀ n, ¬ allowed r θ n → b n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hforbid
    have hn : 0 < n := by
      by_contra! h
      rw [show n = 0 by omega] at hforbid
      exact hforbid (by simp [allowed])
    have hz : (∑ j ∈ Ico 1 n, c j * b (n-j)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
      by_cases h : c j = 0
      · rw [h, zero_mul]
      have hbad : ¬ allowed r θ (n-j) := by
        intro hv
        have ht := add_allowed hr (hs j h) hv
        rw [Nat.add_sub_of_le hj₂.le] at ht
        exact hforbid ht
      rw [ih (n-j) (by omega) hbad, mul_zero]
    have he := hrec n hn
    have hcn : c n = 0 := by
      by_contra h
      exact hforbid (hs n h)
    rw [hz,add_zero,hcn,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hc

theorem square_case {j : ℕ} {θ : ℝ} (ho : j % 2 = 1) (hj : (j:ℝ)*(1-θ)<1) :
    ¬ allowed 2 θ j := by
  have h : 2 * ((j/2 : ℕ):ℝ) + 1 = (j:ℝ) := by
    exact_mod_cast (show 2*(j/2)+1=j by omega)
  unfold allowed
  push_cast
  linarith

#print axioms reciprocal_trace
#print axioms square_case

section Newton

open Polynomial

variable {F : Type*} [Field F]

/-- Divide out one linear factor by a coefficient-by-coefficient telescope. -/
theorem remove_factor (p q : F[X]) (x : F) (hp : p = q * (1-C x * X)) (n : ℕ) :
    (∑ j ∈ range (n+1), p.coeff j * x^(n+1-j)) = q.coeff n * x := by
  induction n with
  | zero =>
    rw [hp, mul_sub, mul_one, ← mul_assoc]
    simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : (∑ j ∈ range (n+1), p.coeff j * x^(n+1+1-j)) =
        (∑ j ∈ range (n+1), p.coeff j * x^(n+1-j))*x := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have ht := mem_range.mp hj
      rw [show n+1+1-j = n+1-j+1 by omega, pow_succ, mul_assoc]
    rw [h,ih,hp,mul_sub,mul_one,← mul_assoc,coeff_sub,coeff_mul_X,coeff_mul_C,
      show n+1+1-(n+1) = 1 by omega, pow_one]
    ring

/-- Newton's identity for the constant-normalized product, including repeated
reciprocals and powers above the degree. -/
theorem newton (S : Finset ι) (x : ι → F) (p : F[X])
    (hp : p = ∏ i ∈ S, (1-C (x i)*X)) (n : ℕ) :
    (∑ j ∈ range (n+1), p.coeff j * ∑ i ∈ S, x i^(n+1-j)) =
      -((n+1:ℕ):F)*p.coeff (n+1) := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  have hid : -((n+1:ℕ):F)*p.coeff (n+1) = -p.derivative.coeff n := by
    rw [coeff_derivative]
    push_cast
    ring
  rw [hid,hp,derivative_prod_finset,finsetSum_coeff,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [remove_factor (∏ j ∈ S, (1-C (x j)*X)) (∏ j ∈ S.erase i, (1-C (x j)*X))
    (x i) (prod_erase_mul _ _ hi).symm n]
  simp [derivative_sub, derivative_mul]

/-- The reciprocal power sum actually vanishes for a factorization over any
field containing the roots. No Newton identity is assumed. -/
theorem trace_of_factors (S : Finset ι) (x : ι → F) (p : F[X])
    (hp : p = ∏ i ∈ S, (1-C (x i)*X)) {r : ℕ} {θ : ℝ} (hr : 0 < r)
    (hs : ∀ j, p.coeff j ≠ 0 → allowed r θ j)
    (n : ℕ) (hn : ¬ allowed r θ n) :
    ∑ i ∈ S, x i ^ n = 0 := by
  have hc : p.coeff 0 ≠ 0 := by
    change constantCoeff p ≠ 0
    rw [hp,map_prod]
    simp
  refine reciprocal_trace p.coeff (fun k => ∑ i ∈ S, x i ^ k) hr hc hs ?_ n hn
  intro k hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := newton S x p hp l
  rw [show range (l+1) = insert 0 (Ico 1 (l+1)) from by ext; simp; omega,
    sum_insert (by simp)] at he
  simpa only [Nat.sub_zero] using he

#print axioms remove_factor
#print axioms newton
#print axioms trace_of_factors

end Newton
end PowerProgressions
