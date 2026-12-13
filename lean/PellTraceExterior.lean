import PellTraceCube

namespace PellTraceExterior

/-- Passing the shifted norm divisibility from the second coordinate to the first. -/
theorem dual_identity {K : Type*} [CommRing K] (a r t : K) :
    a*t-a^2+1 = (1+a*r)*(a*t-a*r+1) - a^2*(r*t-r^2+1) := by
  ring

theorem first_shift_dvd (a r : ℤ) :
    1+a*r ∣ a*PellTraceSquareClass.traceValue a r-a^2+1 := by
  rw [dual_identity, PellTraceCube.shifted_norm]
  refine ⟨a*PellTraceSquareClass.traceValue a r-a*r+1 -
    a^2*(1+a*r)^3*PellTraceCube.shiftedQuotient a (1+a*r), ?_⟩
  ring

/-- The two sums of exponents for the disjoint strips
    [0,25) × [0,v) and [25,25+u) × [0,16). -/
def sumFirst (u v : ℚ) : ℚ := 300*v + 400*u + 8*u*(u-1)
def sumSecond (u v : ℚ) : ℚ := 25*v*(v-1)/2 + 120*u

/-- The leading terms for equal strip dimensions, including the linear remainders. -/
theorem trace_weights (n : ℚ) :
    sumFirst (25*n) (16*n) = 5000*n^2+14600*n ∧
    sumSecond (25*n) (16*n) = 3200*n^2+2800*n ∧
    (25*(16*n)+16*(25*n))*(25*(16*n)+16*(25*n)-2)/4 =
      160000*n^2-400*n := by
  unfold sumFirst sumSecond
  exact ⟨by ring, by ring, by ring⟩

/-- The two exponent sums agree to quadratic order for this choice of widths. -/
theorem digit_weights (n : ℚ) :
    sumFirst (5*n) (4*n) = 200*n^2+3160*n ∧
    sumSecond (5*n) (4*n) = 200*n^2+550*n ∧
    (25*(4*n)+16*(5*n))*(25*(4*n)+16*(5*n)-2)/4 =
      8100*n^2-90*n := by
  unfold sumFirst sumSecond
  exact ⟨by ring, by ring, by ring⟩

/-- Exponent comparisons on log heights, with a common error allowance. -/
theorem exterior_comparison (a r t f s e c : ℝ)
    (hr : 0 ≤ r) (ht : t ≤ 25*a+16*r+c) (hprod : a+r ≤ f)
    (hstrip : s ≤ 2*r/25+e) (htrace : s ≤ a/32+r/50+e)
    (hdigit : s ≤ 2*(a+r)/81+e) (hlower : 25*a+16*r ≤ t) :
    (t+7*r-c)/25-e ≤ f-s ∧ t/25-c/25-e ≤ f-s ∧
    s ≤ t/800+e ∧ 79*f/81-e ≤ f-s := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem first_signed_endpoint :
    26*29^227 < (135270440 : ℤ)^41-16*135270440^39 := by
  decide

/-- In a factorization p²k, every positive divisor below p is already a divisor of k. -/
theorem small_divisor_of_square (p k d : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hsmall : d < p) (hdiv : d ∣ p^2*k) : d ∣ k := by
  have hn : ¬ p ∣ d := fun h => (Nat.not_le_of_lt hsmall) (Nat.le_of_dvd hd h)
  exact ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right 2).dvd_of_dvd_mul_left hdiv

end PellTraceExterior

#print axioms PellTraceExterior.first_shift_dvd
#print axioms PellTraceExterior.exterior_comparison
