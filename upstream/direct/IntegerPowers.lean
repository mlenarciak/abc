import IntegerDirect

/-! Natural exponent cutoffs and the symmetric signed formulation. -/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC TwoNorms.Benchmark Real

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

#print axioms signed_uniform
#print axioms signed_power

end ABCHeight.Direct
