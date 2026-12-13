import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
The scalar interpolation at the end of the spectral localization argument.
A nonzero exponential polynomial cannot vanish on an initial segment
as long as its total number of coefficients. The bound includes variable
degrees and ignores identically zero summands.
-/

open Polynomial
namespace TracePhaseIndependence

variable {K ι : Type*} [Field K]
noncomputable section

/-- Count coefficients up to the leading term, with zero polynomial contributing zero. -/
def cost (f : K[X]) : ℕ := by
  classical
  exact if f = 0 then 0 else f.natDegree + 1

/-- The polynomial remaining after applying the shift minus `b` to `a^n f(n)`. -/
def step (b a : K) (f : K[X]) : K[X] :=
  C a * taylor 1 f - C b * f

theorem cost_step_le (b a : K) (f : K[X]) : cost (step b a f) ≤ cost f := by
  classical
  by_cases hf : f = 0
  · simp [hf, step, cost]
  by_cases h : step b a f = 0
  · simp [h, cost]
  simp only [cost, if_neg hf, if_neg h]
  apply Nat.add_le_add_right
  unfold step
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (natDegree_taylor ..).le) (natDegree_C_mul_le ..))

theorem cost_step_lt {f : K[X]} (hf : f ≠ 0) (a : K) :
    cost (step a a f) < cost f := by
  classical
  by_cases h : step a a f = 0
  · simp [h, cost, hf]
  have hne : taylor 1 f - f ≠ 0 := by
    intro he
    exact h (by rw [step, ← mul_sub, he, mul_zero])
  have hd : (taylor 1 f - f).degree < (taylor 1 f).degree :=
    degree_sub_lt (degree_taylor ..) ((taylor_eq_zero ..).not.mpr hf) (leadingCoeff_taylor ..)
  rw [degree_taylor, degree_eq_natDegree hne, degree_eq_natDegree hf] at hd
  have hn : (taylor 1 f - f).natDegree < f.natDegree := by exact_mod_cast hd
  simp only [cost, if_neg hf, if_neg h]
  rw [step, ← mul_sub]
  exact Nat.add_lt_add_right ((natDegree_C_mul_le ..).trans_lt hn) _

theorem step_ne_zero {f : K[X]} (hf : f ≠ 0) {a b : K} (hab : a ≠ b) :
    step b a f ≠ 0 := by
  intro h
  have he := congrArg (fun p : K[X] ↦ p.coeff f.natDegree) (sub_eq_zero.mp h)
  simp only [coeff_C_mul, coeff_taylor_natDegree] at he
  exact hab (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hf) he)

theorem eval_step (b a : K) (f : K[X]) (n : ℕ) :
    a^n * (step b a f).eval (n : K) =
    a^(n+1) * f.eval ((n+1 : ℕ) : K) - b * (a^n * f.eval (n : K)) := by
  simp only [step, eval_sub, eval_mul, eval_C, taylor_apply, eval_comp, eval_add, eval_X,
    Nat.cast_add, Nat.cast_one, pow_succ]
  ring

variable [CharZero K]

/-- Initial values determine all polynomial coefficients at distinct nonzero bases. -/
theorem exponential_polynomial (s : Finset ι) (a : ι → K) (f : ι → K[X]) (N : ℕ)
    (hinj : Set.InjOn a (↑s : Set ι)) (ha : ∀ i ∈ s, a i ≠ 0)
    (hcost : ∑ i ∈ s, cost (f i) ≤ N)
    (hz : ∀ n : ℕ, n < N → ∑ i ∈ s, a i ^ n * (f i).eval (n : K) = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  induction N generalizing f with
  | zero =>
    intro i hi
    have hu := (Finset.single_le_sum (f := fun j ↦ cost (f j))
      (fun _ _ ↦ Nat.zero_le _) hi).trans hcost
    by_contra hn
    simp [cost, hn] at hu
  | succ N ih =>
    by_contra hf
    push Not at hf
    obtain ⟨j, hj, hjne⟩ := hf
    let g (i : ι) := step (a j) (a i) (f i)
    have hsmall : ∑ i ∈ s, cost (g i) < ∑ i ∈ s, cost (f i) :=
      Finset.sum_lt_sum (fun i _ ↦ cost_step_le _ _ _) ⟨j, hj, cost_step_lt hjne _⟩
    have hg : ∀ i ∈ s, g i = 0 := by
      apply ih g (Nat.le_of_lt_succ (hsmall.trans_le hcost))
      intro n hn
      simp only [g, eval_step, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hz (n+1) (by omega), hz n (by omega), mul_zero, sub_zero]
    have hother (i : ι) (hi : i ∈ s) (hij : i ≠ j) : f i = 0 := by
      by_contra! hne
      exact step_ne_zero hne (fun he ↦ hij (hinj hi hj he)) (hg i hi)
    apply hjne
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f j)
      (f := fun k : Fin (N+1) ↦ (k.val : K)) ?_ ?_ ?_
    · intro k l he
      exact Fin.ext (Nat.cast_injective he)
    · intro k
      have hk := hz k.val k.isLt
      rw [Finset.sum_eq_single_of_mem j hj] at hk
      · exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ (ha j hj))
      · intro i hi hij
        rw [hother i hi hij, eval_zero, mul_zero]
    · have hdeg := (Finset.single_le_sum (f := fun i ↦ cost (f i))
        (fun _ _ ↦ Nat.zero_le _) hj).trans hcost
      simpa [cost, hjne] using hdeg

theorem equal_degree (s : Finset ι) (a : ι → K) (f : ι → K[X]) (A : ℕ)
    (hinj : Set.InjOn a (↑s : Set ι)) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ A)
    (hz : ∀ n : ℕ, n < s.card * (A+1) → ∑ i ∈ s, a i ^ n * (f i).eval (n : K) = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  apply exponential_polynomial s a f _ hinj ha _ hz
  calc
    _ ≤ ∑ _i ∈ s, (A+1) := by
      apply Finset.sum_le_sum
      intro i hi
      unfold cost
      split
      · exact Nat.zero_le _
      · exact Nat.add_le_add_right (hdeg i hi) _
    _ = _ := by simp

end
end TracePhaseIndependence
