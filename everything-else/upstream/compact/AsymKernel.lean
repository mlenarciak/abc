import AsymDefect
import ShiftCost

/-! Repeated factors in successors, including the Mordell benchmark.
All exponents and all primes in both factors can vary. -/
namespace ABCHeight.Asym

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark

theorem divisor_log {h c : ℕ} (hc : 0 < c) (hd : h^2 ∣ c) :
    0 < (h:ℝ) ∧ log h ≤ log c - log (radical c) := by
  have hp : h ≠ 0 := by
    intro he
    simp [he] at hd
    omega
  have hpos : 0 < (h:ℝ) := by positivity
  have hr : 0 < (radical c:ℝ) := Nat.cast_pos.mpr (Probes.radical_pos _)
  have he : radical c = UniqueFactorizationMonoid.radical c := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  have ha : h * radical c ≤ c := he ▸ TwoNorms.square_charge hc hd
  have hx := Real.log_le_log (by positivity)
    (show (h:ℝ)*(radical c:ℝ) ≤ (c:ℝ) by exact_mod_cast ha)
  rw [Real.log_mul hpos.ne' hr.ne'] at hx
  exact ⟨hpos, le_sub_iff_add_le.mpr hx⟩

theorem small_power {b c m h j : ℕ} (hm : 100000 ≤ m) (hb : 0 < b) (he : 1+b=c)
    (hr : log (radical b) ≤ 100) (hH : Digits.cost (m^2) ≤ log c) (hd : h^2 ∣ c)
    (hj : 22401*j ≤ 100*m) : h^j < c := by
  have hc : 0 < c := by omega
  have hp : 0 < (c:ℝ) := by positivity
  obtain ⟨hh,hq⟩ := divisor_log hc hd
  have ht := smooth_fixed hm hb he hr hH
  have hlog := Real.log_nonneg ((Nat.one_le_cast (α:=ℝ)).mpr (Nat.cast_pos.mp hh))
  have hj' : 22401*(j:ℝ) ≤ 100*m := by exact_mod_cast hj
  have hk : (h:ℝ)^j < (c:ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) hp, Real.log_pow]
    have hx := mul_le_mul_of_nonneg_right hj' hlog
    linarith only [hx,ht,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) m)]
  exact_mod_cast hk

theorem factor_left {c D Y j : ℕ} (hc : 0 < c) (hd : c = D*Y^2)
    (hj : 1 ≤ j) (hy : Y^(2*j) < c) : c^(j-1) < D^j := by
  have hp : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hd
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
  calc
    c * c^(j-1) = c^j := by rw [← pow_succ',Nat.sub_add_cancel hj]
    _ = D^j*Y^(2*j) := by rw [hd,mul_pow,pow_mul]
    _ < D^j*c := Nat.mul_lt_mul_of_pos_left hy (by positivity)
    _ = c*D^j := by ring

theorem step_cost {k n : ℕ} (hk : 1900+108*k ≤ 50*n) :
    Digits.cost ((100000*2^k)^2) ≤ (tower n:ℝ) := by
  have hn : 1 ≤ n := by omega
  have hm : 100000 ≤ 100000*2^k :=
    Nat.le_mul_of_pos_right _ (by positivity)
  apply Shift.fits (size hm) hn
  have hkn : 1900+108*(k:ℝ) ≤ 50*(n:ℝ) := by exact_mod_cast hk
  have hl := mul_le_mul_of_nonneg_right hkn (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  push_cast
  rw [show (100000:ℝ)=10^5 by norm_num,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [hl,Shift.log_ten_bounds.2,Real.log_two_gt_d9]

theorem square_tower {b c h k n : ℕ} (hb : 0 < b) (he : 1+b=c)
    (hr : log (radical b) ≤ 100) (hk : 1900+108*k ≤ 50*n)
    (hH : (tower n:ℝ) ≤ log c) (hd : h^2 ∣ c) : h^(446*2^k) < c := by
  have hm : 100000 ≤ 100000*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  refine small_power hm hb he hr ((step_cost hk).trans hH) hd ?_
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem smooth_entry (b : ℕ) : log (radical (A b)) ≤ 100 := by
  have he : radical (A b) = UniqueFactorizationMonoid.radical (A b) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  have ha : UniqueFactorizationMonoid.radical (A b) ≤ 377 := by
    unfold A
    rw [UniqueFactorizationMonoid.radical_pow _ (by decide : 2 ≠ 0)]
    simpa only [mul_one] using TwoNorms.Benchmark.radical_le b
  rw [he]
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
    (show ((UniqueFactorizationMonoid.radical (A b) : ℕ) : ℝ) ≤ 2^9 by
      exact_mod_cast ha.trans (by decide : 377 ≤ 2^9))
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith [Real.log_two_lt_d9]



private theorem high {m b : ℕ} (h : tower m ≤ 6*b) :
    (tower m:ℝ) ≤ log (F b) :=
  (show (tower m:ℝ) ≤ 6*(b:ℝ) by exact_mod_cast h).trans (height_lower b)

theorem divisor_38 {b h : ℕ} (hd : h^2 ∣ F b) (hb : tower 38 ≤ 6*b) :
    h^446 < F b := by
  have he : 1 + A b = F b := by rw [add_comm, triple_sum]
  have hx := square_tower (k:=0) (A_pos b) he (smooth_entry b) (by decide) (high hb) hd
  simpa only [pow_zero,mul_one] using hx

theorem kernel_38 {b D Y : ℕ} (hd : F b = D*Y^2) (hb : tower 38 ≤ 6*b) :
    F b^222 < D^223 := by
  have hy : Y^2 ∣ F b := by rw [hd]; exact dvd_mul_left _ _
  have hh : Y^(2*223:ℕ) < F b := by rw [show (2*223:ℕ)=446 by decide]; exact divisor_38 hy hb
  have hx := factor_left (j:=223) (F_pos b) hd (by decide) hh
  rwa [show (223-1:ℕ)=222 by decide] at hx

end ABCHeight.Asym
