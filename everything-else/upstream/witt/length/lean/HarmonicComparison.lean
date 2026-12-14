import DegreeBounds

/-!
# From a finite sum of floors to four explicit length bounds

The upper bound in `ThreeShifts` is the output of the reciprocal chart
and the additive shift estimate. The reduction to that bound is a
mathematical proof in the paper. These theorems handle the resulting
inequalities, including the floor corrections.
-/

open Finset Real

namespace ABCHeight.Length

/-- Count active coordinates along the Frobenius chains. -/
def chainCount (q r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => r + chainCount q (r/q) k

theorem chainCount_eq (q r k : ℕ) :
    chainCount q r k = ∑ b ∈ range k, r / q^b := by
  induction k generalizing r with
  | zero => simp [chainCount]
  | succ k ih =>
    rw [chainCount, ih, sum_range_succ']
    simp only [pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, pow_succ']
    exact Nat.add_comm _ _

theorem chainCount_le (q r k : ℕ) (hq : 1 ≤ q) :
    chainCount q r k * (q-1) ≤ r*q := by
  induction k generalizing r with
  | zero => simp [chainCount]
  | succ k ih =>
    rw [chainCount, Nat.add_mul]
    have hr := Nat.div_mul_le_self r q
    calc
      _ ≤ r*(q-1)+r := Nat.add_le_add_left ((ih (r/q)).trans hr) _
      _ = r*q := by
        cases q with
        | zero => omega
        | succ q => simp [Nat.mul_succ]

theorem chainCount_short {q r : ℕ} (h : r < q) (k : ℕ) :
    chainCount q r (k+1) = r := by
  rw [chainCount, Nat.div_eq_of_lt h, chainCount_eq]
  simp

/-- All quantities except lengths and floor counts are normalized by the
degree of the section at index `n`. The finite sum is allowed to run to
any positive cutoff in the displayed bound. -/
def ThreeShifts (d : ℕ → ℝ) (n p : ℕ) (v u : ℝ) : Prop :=
  ∀ j : ℕ, 4 ≤ j → j ≤ n →
    ∃ (m N : ℝ) (k : ℕ), d j - 3*v ≤ 2*m ∧ 2*m ≤ d j ∧
      (j:ℝ) * d j ≤ partialSum d j + 2*N ∧
      N ≤ 3*m + ((j-3:ℕ):ℝ)*(d j+u-2*m) +
        (chainCount (p^3) (j-3) (k+1) : ℝ)*(d j-2*m) +
        (( (j-3) / p^3 : ℕ) : ℝ) * p / (p-1) * v

variable {p n : ℕ} {u v : ℝ} {d : ℕ → ℝ}

theorem ThreeShifts.short (h : ThreeShifts d n p v u) (hp : n < p^3 + 3) :
    Energy d n v u 0 := by
  intro j hj hn
  obtain ⟨m, N, k, hm, _, hl, hu⟩ := h j hj hn
  refine ⟨m, N, hm, hl, ?_⟩
  have hr : j-3 < p^3 := by omega
  rw [chainCount_short hr, Nat.div_eq_of_lt hr, Nat.cast_sub (by omega : 3 ≤ j)] at hu
  norm_num at hu
  linarith only [hu]

theorem chainCount_uniform (hp : 3 ≤ p) (r k : ℕ) :
    (chainCount (p^3) r k : ℝ) ≤ 27/26*r := by
  have hq : 27 ≤ p^3 := Nat.pow_le_pow_left hp 3
  have hc := chainCount_le (p^3) r k (by omega)
  have he : 26 * chainCount (p^3) r k ≤ 27 * r := by
    rcases le_total (chainCount (p^3) r k) r with hh|hh
    · omega
    have hu := Nat.mul_le_mul_right (chainCount (p^3) r k - r) hq
    rw [Nat.mul_sub, Nat.mul_one] at hc
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm (p^3) (chainCount (p^3) r k),
      Nat.mul_comm (p^3) r] at hu
    omega
  have hr : 26 * (chainCount (p^3) r k : ℝ) ≤ 27 * (r:ℝ) := by exact_mod_cast he
  linarith

theorem missing_uniform (hp : 3 ≤ p) (r : ℕ) :
    ((r / p^3 : ℕ):ℝ) * p / (p-1) ≤ (r:ℝ)/18 := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : (9:ℝ) ≤ (p:ℝ)^2 := by nlinarith
  have h1 : (18:ℝ) ≤ (p:ℝ)^2 * (p-1) := by
    nlinarith only [mul_le_mul hp2 (show 2 ≤ (p:ℝ)-1 by linarith) (by norm_num)
      (sq_nonneg (p:ℝ))]
  have hf : ((r/p^3 : ℕ):ℝ) * (p:ℝ)^3 ≤ (r:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self r (p^3)
  rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (p:ℝ)-1 by linarith),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((r/p^3 : ℕ):ℝ)*p by positivity)]

theorem ThreeShifts.uniform (h : ThreeShifts d n p v u) (hp : 3 ≤ p) (hv : 0 ≤ v) :
    Energy d n v u ((20/117)*v) := by
  intro j hj hn
  obtain ⟨m, N, k, hm, hm', hl, hu⟩ := h j hj hn
  refine ⟨m, N, hm, hl, ?_⟩
  have hw := mul_le_mul_of_nonneg_right (chainCount_uniform hp (j-3) (k+1))
    (sub_nonneg.mpr hm')
  have hf := mul_le_mul_of_nonneg_right (missing_uniform hp (j-3)) hv
  have he : ((j-3:ℕ):ℝ) = (j:ℝ)-3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ j)]
    norm_num
  have hl' := mul_le_mul_of_nonneg_left (show d j - 2*m ≤ 3*v by linarith only [hm])
    (show 0 ≤ ((j-3:ℕ):ℝ) by positivity)
  rw [he] at hu hw hf hl'
  linarith only [hu, hw, hf, hl']

variable {ε : ℝ}

theorem short_range (hl : n+1 ≤ p) : n < p^3 + 3 := by
  have h : p ≤ p^3 := Nat.le_self_pow (by decide : 3 ≠ 0) p
  omega

/-- Prescribed-point tolerances for `p ≥ n+1`. -/
theorem target_large (he : 0 < ε) (hs : ε < 1/100) (hp : 3 ≤ p) (hl : n+1 ≤ p)
    (h : Initial d n (2*ε) (6*(p:ℝ)/(p-1)))
    (e : ThreeShifts d n p (2*ε) (8*ε)) :
    4 + exp (1 / (40*ε)) ≤ (n:ℝ)+1 := by
  have hh := first_factors (n := n) (show (3:ℝ) ≤ p by exact_mod_cast hp)
  exact prescribed he hs h hh.1 (hh.2 (by exact_mod_cast hl))
    (e.short (short_range hl))

/-- Counting tolerances at all three points for `p ≥ n+1`. -/
theorem count_large (he : 0 < ε) (hs : ε < 1/100) (hp : 3 ≤ p) (hl : n+1 ≤ p)
    (h : Initial d n (ε/2) (6*(p:ℝ)/(p-1)))
    (e : ThreeShifts d n p (ε/2) (4*ε)) :
    4 + 5/3 * exp (1 / (14*ε)) ≤ (n:ℝ)+1 := by
  have hh := first_factors (n := n) (show (3:ℝ) ≤ p by exact_mod_cast hp)
  exact counted he hs h hh.1 (hh.2 (by exact_mod_cast hl))
    (e.short (short_range hl))

/-- Prescribed-point tolerances for all `p ≥ 3`. -/
theorem target_all (he : 0 < ε) (hs : ε < 1/100) (hp : 3 ≤ p)
    (h : Initial d n (2*ε) (6*(p:ℝ)/(p-1)))
    (e : ThreeShifts d n p (2*ε) (8*ε)) :
    4 + 1/2 * exp (117 / (4760*ε)) ≤ (n:ℝ)+1 := by
  have hh := first_factors (n := n) (show (3:ℝ) ≤ p by exact_mod_cast hp)
  exact prescribed_odd he hs h hh.1 le_rfl (e.uniform hp (by positivity))

/-- Counting tolerances at all three points for all `p ≥ 3`. -/
theorem count_all (he : 0 < ε) (hs : ε < 1/100) (hp : 3 ≤ p)
    (h : Initial d n (ε/2) (6*(p:ℝ)/(p-1)))
    (e : ThreeShifts d n p (ε/2) (4*ε)) :
    4 + exp (117 / (1658*ε)) ≤ (n:ℝ)+1 := by
  have hh := first_factors (n := n) (show (3:ℝ) ≤ p by exact_mod_cast hp)
  exact counted_odd he hs h hh.1 le_rfl (e.uniform hp (by positivity))


end ABCHeight.Length
