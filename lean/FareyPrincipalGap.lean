import Mathlib.Tactic

/-!
An elementary return inequality for primitive quadratic norms.

The last theorem uses an explicit separation hypothesis for the logarithms.
The algebraic origin of that hypothesis is treated separately.
-/

namespace FareyPrincipalGap

/-- Two neighbors in the Farey sequence of order n, translated by an
integer if necessary. The oriented errors times the opposite denominators
add to the period. -/
theorem bracket (z R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 0 < n) :
    ∃ (q r : ℕ) (a b : ℤ),
      0 < q ∧ 0 < r ∧ q ≤ n ∧ r ≤ n ∧ n < q+r ∧
      0 ≤ q*z-a*R ∧ 0 ≤ b*R-r*z ∧
      r*(q*z-a*R) + q*(b*R-r*z) = R := by
  induction n, hn using Nat.le_induction with
  | base =>
    let a := ⌊z / R⌋
    have ha : (a : ℝ) * R ≤ z := (le_div_iff₀ hR).mp (Int.floor_le _)
    have hb : z < ((a : ℝ) + 1) * R := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one _)
    refine ⟨1, 1, a, a+1, by decide, by decide, by decide, by decide, by decide,
        ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  | succ n hn ih =>
    obtain ⟨q,r,a,b,hq,hr,hqn,hrn,hs,h1,h2,h3⟩ := ih
    by_cases h : n+1 < q+r
    · exact ⟨q,r,a,b,hq,hr,by omega,by omega,h,h1,h2,h3⟩
    by_cases ht : q*z-a*R ≤ b*R-r*z
    · refine ⟨q,q+r,a,a+b,hq,by omega,by omega,by omega,by omega,h1,?_,?_⟩
      · push_cast
        linarith
      · push_cast
        linear_combination h3
    · refine ⟨q+r,r,a+b,b,by omega,hr,by omega,by omega,by omega,?_,h2,?_⟩
      · push_cast
        linarith
      · push_cast
        linear_combination h3

/-- Pair a neighbor with the mediant, one denominator on each
side of the cut. The errors need not be strict. -/
theorem crossing (z R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 0 < n) :
    ∃ (q r : ℕ) (a b : ℤ),
      0 < q ∧ q ≤ n ∧ n < r ∧ r ≤ 2*n ∧
      r*|q*z-a*R| + q*|r*z-b*R| = R := by
  obtain ⟨q,r,a,b,hq,hr,hqn,hrn,hs,h1,h2,h3⟩ := bracket z R hR n hn
  by_cases ht : q*z-a*R ≤ b*R-r*z
  · refine ⟨q,q+r,a,a+b,hq,hqn,hs,by omega,?_⟩
    push_cast
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith :
      ((q:ℝ)+r)*z-((a:ℝ)+b)*R ≤ 0)]
    linear_combination h3
  · refine ⟨r,q+r,b,a+b,hr,hrn,hs,by omega,?_⟩
    push_cast
    rw [abs_of_nonpos (by linarith : (r:ℝ)*z-b*R ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ ((q:ℝ)+r)*z-((a:ℝ)+b)*R)]
    linear_combination h3

/-- Only powers up to twice the cut enter the argument. -/
def Separated (z R M A : ℝ) (n : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → k ≤ 2*n → ∀ j : ℤ,
    2*M ≤ k*A + 2*|k*z-j*R|

theorem interpolation {z R M A : ℝ} {n : ℕ} (hR : 0 < R) (hn : 0 < n)
    (hl : n*M ≤ R) (hu : R ≤ (n+1:ℝ)*M) (sep : Separated z R M A n) :
    (2*n+1:ℝ)*M - R ≤ n*(n+1:ℝ)*A := by
  obtain ⟨q,r,a,b,hq,hqn,hrn,hr,h⟩ := crossing z R hR n hn
  have hq' := sep q hq (by omega) a
  have hr' := sep r (by omega) hr b
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hqn' : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hrn' : (n:ℝ) + 1 ≤ r := by exact_mod_cast hrn
  have hM : 0 < M := pos_of_mul_pos_right (hR.trans_le hu) (by positivity)
  have he : (q+r:ℝ)*M - R ≤ q*r*A := by
    linarith only [mul_le_mul_of_nonneg_left hq' hr0.le,
      mul_le_mul_of_nonneg_left hr' hq0.le, h]
  have hrM : R ≤ r*M := hu.trans (mul_le_mul_of_nonneg_right hrn' hM.le)
  apply le_of_mul_le_mul_left _ (mul_pos hq0 hr0)
  have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr hqn') (show 0 ≤ (n:ℝ)+1 by
    positivity)) (sub_nonneg.mpr hrM)
  have hd := mul_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hrn')) (sub_nonneg.mpr hl)
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ (n:ℝ)*(n+1) by positivity), hc, hd]

/-- The piecewise linear bound contains the quadratic bound, with an
explicit remainder which vanishes only at the two end points. -/
theorem effective {z R M A : ℝ} {n : ℕ} (hR : 0 < R) (hn : 0 < n)
    (hl : n*M ≤ R) (hu : R ≤ (n+1:ℝ)*M) (sep : Separated z R M A n) :
    (R-n*M)*((n+1:ℝ)*M-R) ≤ n*(n+1:ℝ)*(R*A-M^2) := by
  have h := interpolation hR hn hl hu sep
  linarith only [mul_le_mul_of_nonneg_left h hR.le]

theorem quadratic {z R M A : ℝ} {n : ℕ} (hR : 0 < R) (hn : 0 < n)
    (hl : n*M ≤ R) (hu : R ≤ (n+1:ℝ)*M) (sep : Separated z R M A n) :
    M^2 ≤ R*A := by
  have h := effective hR hn hl hu sep
  have hp := (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)).trans h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact sub_nonneg.mp
    (nonneg_of_mul_nonneg_right hp (show 0 < (n:ℝ)*(n+1) by positivity))

end FareyPrincipalGap

#print axioms FareyPrincipalGap.interpolation
#print axioms FareyPrincipalGap.quadratic
