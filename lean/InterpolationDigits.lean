import Mathlib.Tactic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Roots

/-!
Selected finite steps of Note 108. In particular the univariate
exponential interpolation used in the deletion argument is proved
for arbitrary distinct nonzero bases in characteristic zero.
-/

namespace InterpolationDigits
open Finset Function Polynomial

section Interpolation

variable {ι R : Type*} [Field R]

/-- Shift minus a scalar on one-sided sequences. -/
def step (a : R) (f : ℕ → R) : ℕ → R := fun n => f (n+1) - a * f n

theorem step_commute (a b : R) : Function.Commute (step a) (step b) := by
  intro f
  funext n
  unfold step
  ring

theorem step_eigen {a : R} {f : ℕ → R} (h : step a f = 0)
    (b : R) (m n : ℕ) : (step b)^[m] f n = (a-b)^m * f n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply']
    change (step b)^[m] f (n+1) - b * (step b)^[m] f n = _
    have hf : f (n+1) = a * f n := sub_eq_zero.mp (congrFun h n)
    rw [ih,ih,hf,pow_succ]
    ring

/-- Distinct generalized eigenspaces of the shift are independent
already on the first sum of their multiplicities many positions. -/
theorem first_zeros (S : Finset ι) (a : ι → R)
    (ha : Set.InjOn a S) (d : ι → ℕ) (f : ι → ℕ → R)
    (hd : ∀ i ∈ S, (step (a i))^[d i] (f i) = 0)
    (hz : ∀ n : ℕ, n < ∑ i ∈ S, d i → ∑ i ∈ S, f i n = 0) :
    ∀ i ∈ S, f i = 0 := by
  classical
  suffices H : ∀ u : ℕ, (∑ i ∈ S, d i) = u → ∀ i ∈ S, f i = 0 from H _ rfl
  intro u
  induction u generalizing d f with
  | zero =>
    intro he i hi
    have hu := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi
    have hv : d i = 0 := by omega
    simpa [hv] using hd i hi
  | succ u ih =>
    intro he
    obtain ⟨i,hi,hpos⟩ : ∃ i ∈ S, d i ≠ 0 := by
      by_contra! h
      rw [sum_eq_zero h] at he
      omega
    let d' : ι → ℕ := fun j => if j = i then d j - 1 else d j
    have hsum : ∑ j ∈ S, d' j = u := by
      rw [← add_sum_erase S _ hi]
      rw [← add_sum_erase S _ hi] at he
      have hh : ∑ j ∈ S.erase i, d' j = ∑ j ∈ S.erase i, d j := by
        apply sum_congr rfl
        intro j hj
        simp [d', (mem_erase.mp hj).1]
      rw [hh]
      simp only [d', if_true]
      omega
    have hg : ∀ j ∈ S, step (a i) (f j) = 0 := by
      apply ih d' (fun j => step (a i) (f j)) _ _ hsum
      · intro j hj
        by_cases hji : j = i
        · subst j
          have hdi : d i = d' i + 1 := by
            simp only [d', if_true]
            omega
          rw [← iterate_succ_apply, Nat.succ_eq_add_one, ← hdi, hd i hi]
        · have hdj : d' j = d j := if_neg hji
          rw [hdj, ((step_commute (a j) (a i)).iterate_left (d j)) (f j), hd j hj]
          funext n
          simp [step]
      · intro n hn
        rw [hsum] at hn
        simp only [step, sum_sub_distrib, ← mul_sum, hz (n+1) (by omega), hz n (by omega),
          mul_zero, sub_zero]
    have other : ∀ j ∈ S, j ≠ i → f j = 0 := by
      intro j hj hji
      funext n
      have h := step_eigen (hg j hj) (a j) (d j) n
      rw [hd j hj, Pi.zero_apply] at h
      have heq : a i - a j ≠ 0 := sub_ne_zero.mpr fun e => hji (ha hj hi e.symm)
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ heq)
    have hzero : f i 0 = 0 := by
      have hz0 := hz 0 (by omega)
      rwa [sum_eq_single_of_mem i hi (fun j hj hji => by rw [other j hj hji, Pi.zero_apply])] at hz0
    intro j hj
    by_cases hji : j = i
    · subst j
      funext n
      change f i n = 0
      induction n with
      | zero => exact hzero
      | succ n ihn =>
        have hf : f i (n+1) = a i * f i n := sub_eq_zero.mp (congrFun (hg i hi) n)
        rw [hf, ihn, mul_zero]
    exact other j hj hji

/-- Conjugating the shift by an exponential yields forward differences. -/
theorem step_exp (a c x : R) (g : R → R) (m n : ℕ) :
    (step a)^[m] (fun k : ℕ => c * a ^ k * g (x+k)) n =
      c * a ^ (n+m) * ((fwdDiff (1 : R))^[m] g) (x+n) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply' (fwdDiff (1 : R))]
    simp only [step, ih, fwdDiff, Nat.cast_add, Nat.cast_one, pow_add, pow_one, add_assoc]
    ring

/-- On any interval, the sum of the orders needed for the distinct bases
suffices for exact exponential interpolation. The factors c may absorb
the initial powers of the bases at an arbitrary starting position. -/
theorem interpolation [CharZero R] (S : Finset ι) (a c : ι → R)
    (x : R) (ha : Set.InjOn a S) (hne : ∀ i ∈ S, a i ≠ 0 ∧ c i ≠ 0)
    (d : ι → ℕ) (P : ι → R[X]) (hd : ∀ i ∈ S, (P i).natDegree < d i)
    (hz : ∀ n : ℕ, n < ∑ i ∈ S, d i →
      ∑ i ∈ S, c i * a i ^ n * (P i).eval (x+n) = 0) :
    ∀ i ∈ S, P i = 0 := by
  let f : ι → ℕ → R := fun i n => c i * a i ^ n * (P i).eval (x+n)
  have he : ∀ i ∈ S, (step (a i))^[d i] (f i) = 0 := by
    intro i hi
    funext n
    unfold f
    rw [step_exp (a i) (c i) x (fun y => (P i).eval y),
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hd i hi)]
    simp
  have hf := first_zeros S a ha d f he hz
  intro i hi
  apply (P i).eq_zero_of_infinite_isRoot
  have hinj : Injective (fun n : ℕ => x + (n : R)) := by
    intro m n e
    exact Nat.cast_injective (add_left_cancel e)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  have hfn : c i * a i ^ n * (P i).eval (x+n) = 0 := congrFun (hf i hi) n
  exact (mul_eq_zero.mp hfn).resolve_left (mul_ne_zero (hne i hi).2
    (pow_ne_zero n (hne i hi).1))

end Interpolation

section Budget

/-- Sufficient dimension drop from the logarithmic bounds on the
incidence ratios. Here n₀ denotes the initial dimension. -/
theorem deletion_drop {P l n n₀ : ℝ} (hP : 20 ≤ P) (hn : 0 ≤ n) (hle : n ≤ n₀)
    (h : (100 + (n₀-n))*P + 100*n ≤ 13*P*l) :
    n₀ ≤ P*(l-2) := by
  nlinarith [mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr hle)]

/-- The factor in the interior shrinks by at least exp(-1/10) per
stage. This includes the case of one large final deletion. -/
theorem interior_step {P n₀ d d' : ℝ} (hn : 0 < n₀) (h : n₀ ≤ P*(d'-d)) :
    11 * Real.exp (-(d'*P)/(10*n₀)) ≤ 10 * Real.exp (-(d*P)/(10*n₀)) := by
  have he : (11:ℝ) ≤ 10 * Real.exp (1/10) := by
    linarith [Real.add_one_le_exp (1/10)]
  have he' : (1:ℝ)/10 + -(d'*P)/(10*n₀) ≤ -(d*P)/(10*n₀) := by
    field_simp
    linarith
  calc
    _ ≤ (10 * Real.exp (1/10)) * Real.exp (-(d'*P)/(10*n₀)) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 10 * Real.exp (1/10 + -(d'*P)/(10*n₀)) := by rw [Real.exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (by norm_num)

/-- A telescoping bound for the total interior cost. -/
theorem interior_total {N : ℕ} (a : ℕ → ℝ) (h0 : a 0 = 1) (hN : 0 ≤ a N)
    (h : ∀ i < N, 11 * a (i+1) ≤ 10 * a i) :
    ∑ i ∈ range N, a i ≤ 11 := by
  have hh : ∑ i ∈ range N, a i ≤ ∑ i ∈ range N, (11*a i - 11*a (i+1)) := by
    apply sum_le_sum
    intro i hi
    linarith [h i (mem_range.mp hi)]
  rw [sum_range_sub' (fun i => 11*a i), h0] at hh
  linarith

/-- Accounting for the reserve, the ordinary probes and the one
possible long probe. The hypotheses hold in the large-K range. -/
theorem total_budget {P K T n c₁ c : ℝ} (hP : 0 < P) (hK : 0 < K)
    (hc : 0 < c₁) (hs : 1000*c₁ < c)
    (hn : n*P ≤ K) (hT : (22+4*T)*P ≤ K) :
    c₁*(11*(n+2)+n+4*T)/K < c/(2*P) := by
  rw [div_lt_div_iff₀ hK (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hn hc.le,
    mul_le_mul_of_nonneg_left hT hc.le, mul_lt_mul_of_pos_right hs hK, mul_pos hc hK]

end Budget

end InterpolationDigits
