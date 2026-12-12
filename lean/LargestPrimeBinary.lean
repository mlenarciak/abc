import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite comparisons for largest-prime-binary.tex. The quadratic prime
splitting, estimates for logarithmic forms, interpolation argument and
passage to asymptotics are written mathematics.
-/
namespace LargestPrimeBinary
open Finset

/-- Crossing the tail counts gives the first moment with logarithmic
weights. In the applications i denotes an unramified rational prime. -/
theorem sum_tail {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (e : ι → ℕ) (M : ℕ) (he : ∀ i ∈ s, e i ≤ M) :
    (∑ i ∈ s, (e i : ℝ) * w i) =
      ∑ a ∈ range M, ∑ i ∈ s, if a+1 ≤ e i then w i else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have h : (range M).filter (fun a => a+1 ≤ e i) = range (e i) := by
    ext a
    have := he i hi
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Insert the pointwise upper bound for the depth into the logarithm
of the leading moment term. The expression is multiplied by k+1. -/
theorem moment_exponents (k W X : ℝ) :
    (k+1)*W + k*(W-k*X) + X =
      (2*k+1)*W + (1-k)*(k+1)*X := by ring

/-- For X=W exp(t/132), log M≤log X+log L−t/52.
Here w=log W and l=log L. The moments in (6) and (7)
have strictly more saving than t/5500 before logarithmic factors. -/
theorem binary_margin (w l t x m : ℝ) (ht : 0 < t)
    (hx : x = w + t/132) (hm : m ≤ x + l - t/52) :
    x + m < 2*w + l - t/5500 ∧
    x + 2*m/3 ≤ 5*w/3 + 2*l/3 - t/5148 ∧
    x + 2*m/3 < 5*w/3 + 2*l/3 - t/5500 ∧
    m + l < w + 2*l - t/5500 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- At W=n^(3/5) the range covers Y_n and leaves a strict error margin. -/
theorem main_threshold (t u : ℝ) (ht : 0 < t) (hu : 3*t/5 < u) :
    t/220 < u/132 ∧ t/10000 < u/5500 := by constructor <;> linarith

/-- The three scales in (8) in logarithmic coordinates.
Write h=log H, l=log L, w=log W. -/
theorem cofactor_choices (h l : ℝ) (hl : 0 ≤ l) (hh : l ≤ h) :
    let w := if h ≤ 3*l then (h-l)/2 else
      if h ≤ 4*l then h-2*l else (3*h-2*l)/5
    0 ≤ w ∧ w ≤ h-l ∧
      (2*w+l = h ∨ (l ≤ w ∧ (5*w+2*l)/3 ≤ h ∧ w+2*l ≤ h)) := by
  dsimp only
  split_ifs with h₁ h₂
  · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, by linarith, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨by linarith, by linarith, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩

/-- Weighted transfer from u=D V² to the part of V above a cutoff.
Only the sum over the selected primes is needed. -/
theorem square_mass {ι : Type*} (s : Finset ι) (w d v e : ι → ℝ)
    (x err c : ℝ)
    (he : ∀ i ∈ s, e i = d i + 2 * v i)
    (hd : ∑ i ∈ s, d i * w i ≤ x/2 + c)
    (hm : 2*x-err ≤ ∑ i ∈ s, e i * w i) :
    3*x/4 - (err+c)/2 ≤ ∑ i ∈ s, v i * w i := by
  have hh : ∑ i ∈ s, e i * w i =
      (∑ i ∈ s, d i * w i) + 2 * ∑ i ∈ s, v i * w i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i hi]
    ring
  linarith

/-- The order shift at a norm-one inert prime. -/
theorem inert_shift {G : Type*} [CommGroup G] {p : ℕ} (z : G) :
    z^p / z⁻¹ = z^(p+1) := by rw [div_inv_eq_mul, pow_succ]

end LargestPrimeBinary

#print axioms LargestPrimeBinary.sum_tail
#print axioms LargestPrimeBinary.moment_exponents
#print axioms LargestPrimeBinary.binary_margin
#print axioms LargestPrimeBinary.main_threshold
#print axioms LargestPrimeBinary.cofactor_choices
#print axioms LargestPrimeBinary.square_mass
#print axioms LargestPrimeBinary.inert_shift
