import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected finite calculations for the argument on sums of almost units.
The codimension estimate is normalized by the number of ambient
monomials. The hypotheses of the slope lemmas are the degree and order
inequalities from the paper. These calculations do not formalize the
Subspace Theorem or the extraction of a field of sequences.
-/

namespace AlmostSparseUnits

/-- Normalized box codimension for sides x_i = b_i / (N+1). -/
theorem box_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ 2 * x i ≤ 1) :
    let A := ∏ i ∈ s, (1 - x i)
    let B := ∏ i ∈ s, (1 - 2 * x i)
    0 ≤ A ∧ A ≤ 1 ∧ 0 ≤ B ∧ B ≤ A ∧
    A-B ≤ ∑ i ∈ s, x i ∧
    0 ≤ 1-2*A+B ∧ 1-2*A+B ≤ (∑ i ∈ s, x i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert i t hi ih =>
    obtain ⟨hl,hu⟩ := hx i (Finset.mem_insert_self _ _)
    obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have hv : 0 ≤ 1-x i := by linarith
    have hw : 0 ≤ 1-2*x i := by linarith
    refine ⟨mul_nonneg hv ha,?_,mul_nonneg hw hc,?_,?_,?_,?_⟩
    · nlinarith
    · nlinarith [mul_nonneg hw (sub_nonneg.mpr hd)]
    · nlinarith [mul_nonneg hl (sub_nonneg.mpr hb),
                  mul_nonneg hl (sub_nonneg.mpr hd)]
    · nlinarith [mul_nonneg hl (sub_nonneg.mpr hd)]
    · nlinarith [mul_nonneg hl (sub_nonneg.mpr he)]

/-- A root or product of j roots of the Gaussian reciprocal
binomial has integral 13-adic order only at degrees divisible by h. -/
theorem valuation_degree (h a j : ℤ)
    (hj : h ∣ j*(1+h*a)) : h ∣ j := by
  obtain ⟨k,hk⟩ := hj
  refine ⟨k-j*a,?_⟩
  linear_combination hk

theorem conjugate_product {K : Type*} [CommRing K] (Z a I : K)
    (h : ℕ) (hI : I^2 = -1) :
    (Z^h-13*I*a)*(Z^h+13*I*a) = Z^(2*h)+169*a^2 := by
  rw [mul_comm 2 h, pow_mul]
  linear_combination -169*a^2*hI

/-- Exact triangular correction after dividing by the horizontal box. -/
theorem box_limit (L l C M : ℝ) (hl : l ≤ L)
    (hs : 0 ≤ L*(L+1)/2*C - ((L-l+1)*M+(L-l)*(L-l+1)/2*C)) :
    M ≤ C*(l + l*(l-1)/(2*(L-l+1))) := by
  have hp : 0 < L-l+1 := by linarith
  rw [mul_add,mul_div_assoc',← sub_le_iff_le_add']
  apply (le_div_iff₀ (by positivity)).mpr
  linarith


/-- Saturation of the two norm inequalities at each place. -/
theorem norm_pair (k l D m F A B : ℝ) (hk : 0 < k)
    (hD : A ≤ l*D) (hm : B ≤ l*m) (hd : F = k*D+m)
    (hn : k*A+B = l*F) : A = l*D ∧ B = l*m := by
  rw [hd] at hn
  have ha : A = l*D := by
    by_contra h
    linarith [mul_pos hk (sub_pos.mpr (lt_of_le_of_ne hD h))]
  constructor
  · exact ha
  · rw [ha] at hn
    linarith

/-- A nonzero coefficient at exponent i forces i*s ≤ 2 floor(i/k). -/
theorem coefficient (s i l h j w : ℝ)
    (hs : l*s = 2*h) (hw : 2*(h-j) ≤ w) (hu : w ≤ (l-i)*s) :
    i*s ≤ 2*j := by linarith

/-- Slopes above two thirds from equations of degree at most four. -/
theorem low_degree (h l : ℕ) (s : ℝ) (hl : 1 ≤ l) (hu : l ≤ 4)
    (hh : 2*h ≤ l) (hs : (l:ℝ)*s = 2*(h:ℝ)) (ht : 2/3 < s) :
    s = 1 := by
  have hb : h ≤ 2 := by omega
  interval_cases l <;> interval_cases h <;> norm_num at * <;> linarith

/-- Iterating the rank bound at the moving place eliminates the
fixed cost of a basis. Here the logarithms are already in base 29. -/
theorem moving_mass (k e f l s g C : ℝ) (he : 0 < e) (hl : 0 < l)
    (hke : k = g * e)
    (ht : ∀ t : ℕ, 1 ≤ t →
        g * t * s * l ≤ C + 2 * f * t) :
    k * s / 2 ≤ e * f / l := by
  have hc : g * s * l ≤ 2 * f := by
    by_contra! h
    obtain ⟨t, ht'⟩ := exists_nat_gt (max (0 : ℝ) (C / (g*s*l-2*f)))
    have hpos : (0 : ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht'
    have hpos' : 0 < t := by exact_mod_cast hpos
    have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp (lt_of_le_of_lt (le_max_right _ _) ht')
    linarith [ht t hpos']
  rw [hke]
  apply (le_div_iff₀ hl).mpr
  linarith [mul_le_mul_of_nonneg_left hc he.le]

/-- Comparison with the valuation of the norm in the prime case. -/
theorem residue_degree (s f h l : ℝ) (hl : 0 < l)
    (hn : l*s = 2*h) (hm : 2*s/2 ≤ 2*f/l) (hr : f ≤ h) :
    f = h := by
  have := (le_div_iff₀ hl).mp hm
  linarith

/-- If all places above F have equal local degree, an individual
place accounting for more than half of the total degree is unique. -/
theorem one_place (s l e f : ℝ) (n : ℕ)
    (hl : 0 < l) (hs : 3/4 ≤ s) (hm : s ≤ e*f/l)
    (hn : (n : ℝ)*(e*f) = l) : n = 1 := by
  have hb : 3*l/4 ≤ e*f := by
    linarith [(le_div_iff₀ hl).mp (hs.trans hm)]
  by_cases h : n = 0
  · rw [h] at hn
    norm_num at hn
    linarith
  by_contra hx
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  nlinarith

end AlmostSparseUnits

#print axioms AlmostSparseUnits.box_bound
#print axioms AlmostSparseUnits.valuation_degree
#print axioms AlmostSparseUnits.conjugate_product
#print axioms AlmostSparseUnits.box_limit
#print axioms AlmostSparseUnits.norm_pair
#print axioms AlmostSparseUnits.coefficient
#print axioms AlmostSparseUnits.low_degree

#print axioms AlmostSparseUnits.moving_mass
#print axioms AlmostSparseUnits.residue_degree
#print axioms AlmostSparseUnits.one_place
