import FareyPrincipalGap
import QuadraticReturnPair
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Explicit lower bounds for the size of every nontrivial primitive
norm below the radicand with a norm-minus-one fundamental unit.
-/

namespace QuadraticReturn

open FareyPrincipalGap Real

variable {m : ℤ} {t e f x y : ℝ}

/-- The two conjugates, when unequal, cannot both have absolute
value strictly below the square root of the radicand. -/
theorem Pair.spread (h : Pair t x y) (ht : 0 < t) (hn : x ≠ y) :
    t ≤ |x| ∨ t ≤ |y| := by
  obtain ⟨a,b,hx,hy⟩ := h
  have hb : b ≠ 0 := by
    rintro rfl
    simp [hx,hy] at hn
  by_contra! hsmall
  rw [abs_lt,abs_lt] at hsmall
  rcases lt_or_gt_of_ne hb with h'|h'
  · have hb' : (b:ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hb' ht.le]
  · have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    linarith [mul_le_mul_of_nonneg_right hb' ht.le]

/-- No positive power can return to the diagonal by a unit shift. -/
def Free (e f x y : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ j : ℤ, x^k*e^j ≠ y^k*f^j

theorem Free.scale {d : ℝ} (h : Free e f (d*x) (d*y)) :
    Free e f x y := by
  intro k hk j heq
  apply h k hk j
  rw [mul_pow,mul_pow, mul_assoc, mul_assoc, heq]

/-- At every exponent, the distance from a unit translate compensates
for any shortfall in the logarithmic norm. -/
theorem separation (he : Pair t e f) (ht : t^2 = (m:ℝ)) (ht0 : 0 < t)
    (hu : e*f = -1) (hf : Free e f x y) (h : Pair t x y)
    (hl : 0 < |x*y|) (n : ℕ) :
    Separated ((log |x| - log |y|)/2) (log |e|) (log t) (log |x*y|) n := by
  intro k hk _ j
  have hn := abs_pos.mp hl
  have hx := left_ne_zero_of_mul hn
  have hy := right_ne_zero_of_mul hn
  have he0 : e ≠ 0 := left_ne_zero_of_mul (hu ▸ (by norm_num : (-1:ℝ) ≠ 0))
  have hf0 : f ≠ 0 := right_ne_zero_of_mul (hu ▸ (by norm_num : (-1:ℝ) ≠ 0))
  have hef : log |e| + log |f| = 0 := by
    rw [← log_mul (abs_ne_zero.mpr he0) (abs_ne_zero.mpr hf0), ← abs_mul, hu]
    simp
  have hs' := (h.pow ht k).mul ht (he.zpow ht hu (-j))
  rw [abs_mul, log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy)]
  rcases hs'.spread ht0 (hf k hk (-j)) with h1|h1
  · have h2 := log_le_log ht0 h1
    rw [abs_mul, abs_pow, abs_zpow, log_mul (by positivity) (by positivity),
      log_pow, log_zpow, Int.cast_neg] at h2
    linarith only [h2, le_abs_self ((k:ℝ)*((log |x|-log |y|)/2)-j*log |e|)]
  · have h2 := log_le_log ht0 h1
    rw [abs_mul, abs_pow, abs_zpow, log_mul (by positivity) (by positivity),
      log_pow, log_zpow, Int.cast_neg, show log |f| = -log |e| by linarith only [hef]] at h2
    linarith only [h2, neg_le_abs ((k:ℝ)*((log |x|-log |y|)/2)-j*log |e|)]

/-- Lower bound with the interpolation interval supplied explicitly. -/
theorem norm_interpolation (he : Pair t e f) (ht : t^2 = (m:ℝ)) (ht0 : 0 < t)
    (hu : e*f = -1) (hf : Free e f x y) (h : Pair t x y)
    (hl : 0 < |x*y|) (he1 : 1 < |e|)
    (n : ℕ) (hn : 0 < n)
    (hlo : n*log t ≤ log |e|) (hhi : log |e| ≤ (n+1:ℝ)*log t) :
    (2*n+1:ℝ)*log t - log |e| ≤ n*(n+1:ℝ)*log |x*y| :=
  interpolation (log_pos he1) hn hlo hhi (separation he ht ht0 hu hf h hl n)

/-- An integral unit of norm minus one already has one embedding
above the square root of the radicand. -/
theorem norm_gap (he : Pair t e f) (ht : t^2 = (m:ℝ)) (ht0 : 1 < t)
    (hu : e*f = -1) (hf : Free e f x y) (h : Pair t x y)
    (hl : 0 < |x*y|) (he1 : 1 < |e|) :
    (log t)^2 ≤ log |e| * log |x*y| := by
  have ht' : 0 < t := by linarith
  have hm := log_pos ht0
  have hr := log_pos he1
  have ht1 : t ≤ |e| := by
    rcases he.spread ht' (by intro h'; rw [h'] at hu; nlinarith [sq_nonneg f]) with h'|h'
    · exact h'
    · have hp := congrArg (fun z : ℝ => |z|) hu
      simp only [abs_mul, abs_neg, abs_one] at hp
      nlinarith
  have hfloor : 1 ≤ log |e| / log t := (one_le_div hm).mpr (log_le_log ht' ht1)
  let n := ⌊log |e| / log t⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hfloor
  have hlo : (n:ℝ)*log t ≤ log |e| :=
    (le_div_iff₀ hm).mp (Nat.floor_le (by positivity))
  have hhi : log |e| ≤ (n+1:ℝ)*log t :=
    ((div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)).le
  exact quadratic hr hn hlo hhi (separation he ht ht' hu hf h hl n)

/-- Each chord is below the parabola outside its own interval. -/
theorem every_index (he : Pair t e f) (ht : t^2 = (m:ℝ)) (ht0 : 1 < t)
    (hu : e*f = -1) (hf : Free e f x y) (h : Pair t x y)
    (hl : 0 < |x*y|) (he1 : 1 < |e|)
    (n : ℕ) (hn : 0 < n) :
    (2*n+1:ℝ)*log t - log |e| ≤ n*(n+1:ℝ)*log |x*y| := by
  have hm := log_pos ht0
  have hr := log_pos he1
  by_cases hm' : (n:ℝ)*log t ≤ log |e| ∧ log |e| ≤ (n+1:ℝ)*log t
  · exact norm_interpolation he ht (by linarith) hu hf h hl he1 n hn hm'.1 hm'.2
  have hq := norm_gap he ht ht0 hu hf h hl he1
  have hp : (log |e| - n*log t) * (log |e| - (n+1:ℝ)*log t) ≥ 0 := by
    rcases not_and_or.mp hm' with h'|h'
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ (n:ℝ)*(n+1) by positivity),hp]

theorem Free.power_gap (he : Pair t e f) (ht : t^2 = (m:ℝ)) (ht0 : 1 < t)
    (hu : e*f = -1) (hf : Free e f x y) (h : Pair t x y)
    (hl : 0 < |x*y|) (he1 : 1 < |e|)
    (n : ℕ) (hn : 0 < n) :
    (t^2)^(2*n+1) ≤ |x*y|^(2*n*(n+1)) * e^2 := by
  have ht' : 0 < t := by linarith
  have ha : 0 < |x*y| := by linarith
  rw [← sq_abs e]
  have he' : 0 < |e| := by linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  linarith only [every_index he ht ht0 hu hf h hl he1 n hn]



/-- The order-theoretic hypotheses supplying freeness. -/
theorem Primitive.free (h : Primitive t x y) (he : Pair t e f)
    (ht : t^2 = (m:ℝ)) (ht0 : 0 < t)
    (hu : e*f = -1) (hg : GeneratesNormOne t e f)
    (hl : 1 < |x*y|) (hs : |x*y| < t^2) : Free e f x y :=
  fun _ hk j => no_return he ht ht0 hu hg h hl hs hk j

theorem power_gap (he : Pair t e f) (ht : t^2 = (m:ℝ)) (ht0 : 1 < t)
    (hu : e*f = -1) (hg : GeneratesNormOne t e f) (h : Primitive t x y)
    (hl : 1 < |x*y|) (hs : |x*y| < t^2) (he1 : 1 < |e|)
    (n : ℕ) (hn : 0 < n) :
    (t^2)^(2*n+1) ≤ |x*y|^(2*n*(n+1)) * e^2 := by
  have hf := h.free he ht (by linarith) hu hg hl hs
  exact hf.power_gap he ht ht0 hu h.pair (by linarith) he1 n hn

end QuadraticReturn

#print axioms QuadraticReturn.power_gap
