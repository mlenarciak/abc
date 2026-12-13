import WideCapIndex

/-!
The signed form of the Bézout inequality. The sign reduction
and removal of the small-height case follow IntegerDirect and IntegerPowers.
-/
namespace ABCHeight.WideCap
open OAI.NumberTheory.ABC TwoNorms.Benchmark Real

private theorem rad_one (x : ℕ) : 1 ≤ (radical x : ℝ) := by
  have hx : 0 < radical x := by
    unfold radical
    refine Finset.prod_pos fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast hx

theorem strict {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hc : a.Coprime b)
    (hh : (tower j:ℝ) ≤ log c) :
    (c:ℝ) < (radical (a*b*c):ℝ) ^ (1+ε) := by
  have hc' : 0 < c := by omega
  have hR : 0 < (radical (a*b*c):ℝ) := lt_of_lt_of_le zero_lt_one (rad_one _)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow hR]
  exact shifted he hj ha hb hs hc hh

/-- A single positive constant works across every triple. -/
theorem uniform {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hc : a.Coprime b) :
    (c:ℝ) < 3 ^ tower j * (radical (a*b*c):ℝ) ^ (1+ε) := by
  by_cases hh : (tower j:ℝ) ≤ log c
  · exact (strict he hj ha hb hs hc hh).trans_le <|
      le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _)
        (one_le_pow₀ (by norm_num))
  · have hc' : 0 < c := by omega
    have hc3 : (c:ℝ) < 3 ^ tower j := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow]
      exact (lt_of_not_ge hh).trans_le (le_mul_of_one_le_right (by positivity)
        (by linarith [Real.log_three_gt_d9]))
    exact hc3.trans_le <| le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (rad_one _) (by positivity))

def cutoff (p q : ℕ) : ℕ := 3 ^ tower (index p q)

theorem power_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hc : a.Coprime b)
    (hh : cutoff p q ≤ c) :
    c^q < radical (a*b*c) ^ (p+q) := by
  have hc' : 0 < c := by omega
  have hhigh : (tower (index p q):ℝ) ≤ log c := by
    refine le_trans ?_ (Real.log_le_log (by positivity : 0 < (3:ℝ) ^ tower (index p q))
      (show (3:ℝ)^tower (index p q) ≤ c by exact_mod_cast hh))
    rw [Real.log_pow]
    exact le_mul_of_one_le_right (by positivity) (by linarith [Real.log_three_gt_d9])
  have hl := shifted (by positivity) (index_ok hp hq) ha hb hs hc hhigh
  have hr : 0 < radical (a*b*c) :=
    Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hpow : (c:ℝ)^q < (radical (a*b*c):ℝ)^(p+q) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    convert mul_lt_mul_of_pos_left hl (show 0 < (q:ℝ) by positivity) using 1
    field_simp
    ring
  exact_mod_cast hpow

private theorem normalize {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x+y=z ∧ x.Coprime y ∧
      max |a| (max |b| |c|) = (z:ℤ) ∧ (a*b*c).natAbs=x*y*z := by
  have hac : IsCoprime a c := by
    have := cop.neg_right.add_mul_left_right (-1)
    rwa [show -b + a * -1 = c by omega] at this
  have hbc : IsCoprime b c := by
    have := cop.symm.neg_right.add_mul_left_right (-1)
    rwa [show -a + b * -1 = c by omega] at this
  have h₁ : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp cop
  have h₂ : a.natAbs.Coprime c.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hac
  have h₃ : b.natAbs.Coprime c.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hbc
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have h : a.natAbs+b.natAbs=c.natAbs ∨ a.natAbs+c.natAbs=b.natAbs ∨
      b.natAbs+c.natAbs=a.natAbs := by omega
  rcases h with h|h|h
  · exact ⟨_,_,_, by omega, by omega,h,h₁,by omega,rfl⟩
  · exact ⟨_,_,_, by omega, by omega,h,h₂,by omega,by ring⟩
  · exact ⟨_,_,_, by omega, by omega,h,h₃,by omega,by ring⟩

theorem signed_power {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0)
    (hh : (cutoff p q : ℤ) ≤ max |a| (max |b| |c|)) :
    (max |a| (max |b| |c|))^q <
      UniqueFactorizationMonoid.radical (a*b*c) ^ (p+q) := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hmax,habc⟩ := normalize ha hb hc cop hs
  rw [hmax] at hh ⊢
  rw [← Int.radical_natAbs_eq_radical, habc, Nat.radical_eq_prod_primeFactors]
  exact_mod_cast power_bound hp hq hx hy hz hxy (by exact_mod_cast hh)

theorem signed_uniform {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0) :
    ((max |a| (max |b| |c|) : ℤ):ℝ) <
      3 ^ tower j * (UniqueFactorizationMonoid.radical (a*b*c) : ℤ) ^ (1+ε) := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hmax,habc⟩ := normalize ha hb hc cop hs
  rw [hmax, ← Int.radical_natAbs_eq_radical, habc, Nat.radical_eq_prod_primeFactors]
  rw [Int.cast_natCast, Int.cast_natCast]
  exact uniform he hj hx hy hz hxy

theorem signed_strict {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0)
    (hh : (tower j:ℝ) ≤ log ((max |a| (max |b| |c|) : ℤ):ℝ)) :
    ((max |a| (max |b| |c|) : ℤ):ℝ) <
      (UniqueFactorizationMonoid.radical (a*b*c) : ℤ) ^ (1+ε) := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hmax,habc⟩ := normalize ha hb hc cop hs
  rw [hmax, Int.cast_natCast] at hh ⊢
  rw [← Int.radical_natAbs_eq_radical, habc, Nat.radical_eq_prod_primeFactors, Int.cast_natCast]
  exact strict he hj hx hy hz hxy hh

theorem signed_power_at {p q j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hi : index p q = j)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0)
    (hh : (3:ℤ)^tower j ≤ max |a| (max |b| |c|)) :
    (max |a| (max |b| |c|))^q <
      UniqueFactorizationMonoid.radical (a*b*c) ^ (p+q) := by
  apply signed_power hp hq ha hb hc cop hs
  unfold cutoff
  rw [hi, Nat.cast_pow, Nat.cast_ofNat]
  exact hh

theorem signed_tenths
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : IsCoprime a b) (hs : a+b+c=0)
    (hh : (3:ℤ)^tower 18 ≤ max |a| (max |b| |c|)) :
    (max |a| (max |b| |c|))^10 <
      UniqueFactorizationMonoid.radical (a*b*c) ^ 11 := by
  exact signed_power_at (p := 1) (q := 10) (by decide) (by decide)
    index_examples.2.1 ha hb hc cop hs hh

theorem positive : Iut.ClassicalABC := by
  intro ε he
  let j := Joint.expandedIndex (ε/(1+ε))
  have hj : Adequate ε j := by
    refine ⟨le_max_left .., ?_⟩
    unfold j Joint.expandedIndex
    rw [one_div, inv_div]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  refine ⟨3 ^ tower j, ?_⟩
  intro a b c ha hb hab hs
  rw [Nat.radical_eq_prod_primeFactors]
  exact (uniform he hj ha hb hs hab).le

theorem signed : Iut.ClassicalABCInt :=
  Iut.classicalABCInt_of_nat positive

#print axioms signed_uniform
#print axioms signed_strict
#print axioms signed_power
#print axioms signed_tenths
#print axioms positive
#print axioms signed

end ABCHeight.WideCap
