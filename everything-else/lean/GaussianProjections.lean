import Mathlib.Tactic

/-!
Numerical and algebraic steps in the proof about projections of
Gaussian divisors. The Subspace Theorem, the applications of field
norms and Siegel's theorem are written arguments in the note.
-/

namespace GaussianProjections

open Finset

/-- After taking the two base box limits, no positive excess over Dt
can survive all choices of the last side J. -/
theorem box_width {t W : ℝ} (ht : 0 ≤ t) (D : ℕ)
    (box : ∀ J : ℕ, D ≤ J →
      ((J:ℝ) - D + 1)*W ≤ t*∑ j ∈ Ico (J+1-D) (J+1), (j:ℝ)) :
    W ≤ D*t := by
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt (((D:ℝ)-1)*W/(W-D*t))
  let J := N+D
  have hD : D ≤ J := by unfold J; omega
  have hJ : ((D:ℝ)-1)*W < (J:ℝ)*(W-D*t) := by
    refine (div_lt_iff₀ (by linarith : 0 < W-D*t)).mp (lt_of_lt_of_le hN ?_)
    exact_mod_cast (show N ≤ J by unfold J; omega)
  have hc : ∑ j ∈ Ico (J+1-D) (J+1), (j:ℝ) ≤ (D:ℝ)*J := by
    calc
      _ ≤ ∑ _j ∈ Ico (J+1-D) (J+1), (J:ℝ) := by
          apply sum_le_sum
          intro j hj
          exact_mod_cast Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
      _ = _ := by
          rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.sub_sub_self (by omega : D ≤ J+1)]
  linarith [box J hD,mul_le_mul_of_nonneg_left hc ht]

/-- At the two conjugate primes, the cost of the coefficient indexed
by j is the ceiling of τ times the remaining order, at each prime. -/
theorem total_cost (D J : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hj : J ≤ D) :
    2 * ∑ j ∈ range D, (⌈τ * ((J-j : ℕ) : ℝ)⌉₊ : ℝ) ≤
       τ * J * (J+1) + 2*J := by
  have htail : ∑ j ∈ range D, (⌈τ * ((J-j : ℕ) : ℝ)⌉₊ : ℝ) =
      ∑ j ∈ range J, (⌈τ * ((J-j : ℕ) : ℝ)⌉₊ : ℝ) := by
    symm
    apply sum_subset (range_mono hj)
    intro j _ jn
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr jn))]
    simp
  rw [htail]
  have hsum : ∑ j ∈ range J, (⌈τ * ((J-j : ℕ) : ℝ)⌉₊ : ℝ) ≤
      ∑ j ∈ range J, (τ * ((J:ℝ)-j) + 1) := by
    apply sum_le_sum
    intro j hh
    have h := (Nat.ceil_lt_add_one (show 0 ≤ τ * ((J-j : ℕ) : ℝ) by positivity)).le
    rw [Nat.cast_sub (mem_range.mp hh).le] at h ⊢
    exact h
  have he : 2 * ∑ j ∈ range J, (j:ℝ) = (J:ℝ)*(J-1) := by
    clear hsum htail hj
    induction J with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib,sum_const,sum_const,
      card_range,nsmul_eq_mul,nsmul_eq_mul] at hsum
  linarith [congrArg (fun x : ℝ => τ*x) he]


/-- No sequence above the half-allocation threshold can satisfy
all of the finite dimension inequalities in the transcendental case. -/
theorem finite_degree {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hst : s ≤ τ)
    (box : ∀ D J : ℕ, 1 ≤ D → 1 ≤ J → J ≤ D →
      2*(D:ℝ)*J*s ≤ s*D*(D-1)/2 +
        2 * ∑ j ∈ range D, (⌈τ * ((J-j : ℕ) : ℝ)⌉₊ : ℝ)) :
    2*s ≤ τ := by
  by_contra! h
  have hp : 0 < s*(2*s-τ) := mul_pos hs (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*τ^2+4*τ)/(s*(2*s-τ)))
  let D := N+2
  have hd : 2 ≤ D := by unfold D; omega
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hD : 4*τ^2+4*τ < (D:ℝ)*(s*(2*s-τ)) := by
    refine (div_lt_iff₀ hp).mp (lt_of_lt_of_le hN ?_)
    exact_mod_cast (show N ≤ D by unfold D; omega)
  let J := ⌊D*s/τ⌋₊
  have hj : τ*J ≤ D*s := by
    rw [mul_comm]
    exact (le_div_iff₀ hτ).mp (Nat.floor_le (by positivity))
  have hj' : D*s < τ*(J+1) := by
    rw [mul_comm τ]
    exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (D*s/τ))
  have hl : J ≤ D := by
    have := mul_le_mul_of_nonneg_left hst (show 0 ≤ (D:ℝ) by positivity)
    have h₀ : (J:ℝ) ≤ D := (mul_le_mul_iff_right₀ hτ).mp (by linarith)
    exact_mod_cast h₀
  have h1 : 1 ≤ J := by
    by_contra! h0
    rw [show J = 0 by omega, Nat.cast_zero] at hj'
    nlinarith
  have hcost := (box D J (by omega) h1 hl).trans (add_le_add_right (total_cost D J hτ.le hl) _)
  have he : (D*s-τ*J)^2 ≤ τ^2 := by nlinarith
  have hsmall : (D:ℝ)^2*(s*(2*s-τ)) + τ*s*D ≤
      2*τ^2 + 2*τ*(τ+2)*J := by
    linarith [mul_le_mul_of_nonneg_left hcost hτ.le]
  have hbound := mul_le_mul_of_nonneg_left
    (show (J:ℝ) ≤ D by exact_mod_cast hl) (show 0 ≤ 2*τ*(τ+2) by positivity)
  have hfar := mul_lt_mul_of_pos_right hD (show 0 < (D:ℝ) by linarith)
  have hnn : 0 ≤ τ*s*D := by positivity
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ (D:ℝ) by linarith)
    (show 0 ≤ τ^2 by positivity)]


/-- The selected indices in any term of the Sylvester determinant
force its weight into an interval of length Dr. -/
theorem resultant_interval {ι : Type*} (A : Finset ι) (j w : ι → ℝ)
    {D d r s ρ : ℝ} (hr : D*s = r) (ha : (A.card:ℝ) = D+d)
    (hj : ∑ i ∈ A, j i = D*d)
    (h : ∀ i ∈ A, j i*ρ ≤ w i ∧ w i ≤ r - j i*(s-ρ)) :
    D*d*ρ ≤ ∑ i ∈ A, w i ∧ ∑ i ∈ A, w i ≤ D*d*ρ + D*r := by
  constructor
  · rw [← hj,sum_mul]
    exact sum_le_sum (fun i hi => (h i hi).1)
  have he : ∑ i ∈ A, w i ≤ ∑ i ∈ A, (r - j i*(s-ρ)) :=
    sum_le_sum (fun i hi => (h i hi).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,ha,hj] at he
  linarith [congrArg (fun x : ℝ => d*x) hr]

/-- At each root, the polynomial multiplicity condition gives
the stated weighted lower bound for every term. -/
theorem root_term {τ j a r v : ℝ} (ha : 0 ≤ a) (hat : a ≤ τ)
    (hv : max 0 (r-τ*j) ≤ v) :
    r*a ≤ τ*(v+j*a) := by
  obtain ⟨hl,hh⟩ := max_le_iff.mp hv
  linarith [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_right hat hl]

/-- The two prime orders exceed the entire permitted resultant width. -/
theorem two_orders {ι : Type*} (A : Finset ι) (a c z v : ι → ℝ)
    {τ D s r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hD : 0 < D)
    (hs : 2*s > τ) (he : D*s = r) (ha : ∑ i ∈ A, a i = r) (hc : ∑ i ∈ A, c i = r)
    (hz : ∀ i ∈ A, r*a i ≤ τ*z i) (hv : ∀ i ∈ A, r*c i ≤ τ*v i) :
    D*r < (∑ i ∈ A, z i) + ∑ i ∈ A, v i := by
  have h₁ := sum_le_sum hz
  have h₂ := sum_le_sum hv
  rw [← mul_sum, ← mul_sum, ha] at h₁
  rw [← mul_sum, ← mul_sum, hc] at h₂
  have h' : τ*D < 2*r := by linarith [mul_lt_mul_of_pos_right hs hD]
  apply (mul_lt_mul_iff_right₀ hτ).mp
  linarith [mul_lt_mul_of_pos_right h' hr]


/-- At the final point on the proposed unramified cover, every
nonconstant term of the polynomial has order above r. -/
theorem unramified_order {τ r j w v : ℝ} (ht : τ < 1) (hj : 0 < j)
    (hw : r-τ*j ≤ w) (hv : 1 ≤ v) : r < w+j*v := by
  linarith [mul_lt_mul_of_pos_right ht hj, mul_le_mul_of_nonneg_left hv hj.le]

/-- A constant term outside the next power of the maximal ideal
cannot cancel against a sum inside that power. -/
theorem no_cancellation {R ι : Type*} [CommRing R] (I : Ideal R)
    {c : R} (hc : c ∉ I) (S : Finset ι) (g : ι → R)
    (hg : ∀ i ∈ S, g i ∈ I) : c + ∑ i ∈ S, g i ≠ 0 := by
  intro he
  have hh : ∑ i ∈ S, g i ∈ I := I.sum_mem hg
  rw [eq_neg_of_add_eq_zero_left he] at hc
  exact hc (I.neg_mem hh)


/-- The factor widths are probability weights. This form of the
weighted quadratic mean inequality follows by expanding the variance. -/
theorem weighted_square {ι : Type*} (A : Finset ι) (w r : ι → ℝ)
    {R : ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (hs : ∑ i ∈ A, w i = 1)
    (hm : ∑ i ∈ A, w i * r i = R) :
    R^2 ≤ ∑ i ∈ A, w i * (r i)^2 := by
  have h : 0 ≤ ∑ i ∈ A, (w i * (r i)^2 - 2*R * (w i * r i) + R^2 * w i) := by
    refine sum_nonneg fun i hi => ?_
    have hi' := mul_nonneg (hw i hi) (sq_nonneg (r i - R))
    linarith
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm, hs] at h
  linarith

/-- All irreducible factors together give two weighted local-order
bounds that exceed the Sylvester upper bound, including unequal orders. -/
theorem weighted_orders {ι : Type*} (A : Finset ι) (w r b c : ι → ℝ)
    {R D s τ : ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (hs : ∑ i ∈ A, w i = 1)
    (hm : ∑ i ∈ A, w i * r i = R)
    (hτ : 0 < τ) (hR : 0 < R) (hD : 0 < D) (h : τ < 2*s) (he : D*s = R)
    (hb : ∀ i ∈ A, (r i)^2 ≤ τ * b i)
    (hc : ∀ i ∈ A, (r i)^2 ≤ τ * c i) :
    D * R < ∑ i ∈ A, w i * (b i + c i) := by
  have hsq := weighted_square A w r hw hs hm
  have hl : 2 * ∑ i ∈ A, w i * (r i)^2 ≤ τ * ∑ i ∈ A, w i * (b i + c i) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have t : 2 * (r i)^2 ≤ τ * (b i + c i) := by linarith [hb i hi,hc i hi]
    linarith [mul_le_mul_of_nonneg_left t (hw i hi)]
  apply (mul_lt_mul_iff_right₀ hτ).mp
  have h' : D*τ < 2*R := by linarith [mul_lt_mul_of_pos_left h hD]
  linarith [mul_lt_mul_of_pos_right h' hR]

open Polynomial

/-- All repeated factors of a moving linear combination come from
one fixed polynomial, independent of the scalar a. -/
theorem critical_divisor {K : Type*} [Field K] (G H J : K[X]) (a : K)
    (hd : J^2 ∣ G - C a * H) :
    J ∣ derivative G * H - G * derivative H := by
  obtain ⟨V,hV⟩ := hd
  have hh : G = J*J*V + C a * H := by
    rw [sq] at hV
    exact sub_eq_iff_eq_add.mp hV
  rw [hh, derivative_add, derivative_C_mul, derivative_mul, derivative_mul]
  refine ⟨(2 * derivative J * V + J * derivative V)*H - J*V*derivative H, ?_⟩
  ring

/-- Each support bound in a chosen place sums over a Sylvester term.
Neither the placing of the factors nor their individual signs matter. -/
theorem resultant_place {ι : Type*} (A : Finset ι) (j w : ι → ℝ)
    {D d s ρ σ : ℝ} (ha : (A.card:ℝ) = D+d)
    (hj : ∑ i ∈ A, j i = D*d)
    (hw : ∀ i ∈ A, w i ≤ (D - j i)*s + j i*ρ - σ) :
    ∑ i ∈ A, w i ≤ (D+d)*(D*s-σ)-D*d*(s-ρ) := by
  have h : ∑ i ∈ A, w i ≤ ∑ i ∈ A, ((D*s-σ)-j i*(s-ρ)) := by
    apply sum_le_sum
    intro i hi
    linarith [hw i hi]
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,ha,hj] at h

end GaussianProjections
