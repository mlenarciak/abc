import ShiftABC
import PrimeFactorABC

/-!
Derive the integer abc statements from the shifted estimate. The proof uses
the lower-level polynomial, transport and price theorems from OpenAI's
proof. It does not import either published abc endpoint.
-/
namespace ABCHeight.Direct

open OAI.NumberTheory.ABC Real TwoNorms.Benchmark Shift

/-- An arithmetic cutoff. The inequalities avoid a ceiling of a real number. -/
def Adequate (ε : ℝ) (j : ℕ) : Prop :=
  38 ≤ j ∧ 1440000 + 1235716 * ε ≤ 346573 * j * ε

/-- Sufficient inner index for the exponent increment p/q. -/
def index (p q : ℕ) : ℕ :=
  max 38 ((1440000*q + 1235716*p - 1) / (346573*p) + 1)

theorem index_ok {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Adequate ((p:ℝ) / q) (index p q) := by
  refine ⟨le_max_left .., ?_⟩
  have h : (1440000*q + 1235716*p - 1) / (346573*p) < index p q := by
    unfold index
    omega
  have h₁ := (Nat.div_lt_iff_lt_mul (by omega : 0 < 346573*p)).mp h
  have h₂ : 1440000*q + 1235716*p ≤ index p q * (346573*p) := by omega
  have h₃ : (1440000:ℝ)*q + 1235716*p ≤ index p q * (346573*p) := by exact_mod_cast h₂
  field_simp
  linarith only [h₃]

theorem index_examples :
    index 1 4 = 38 ∧ index 1 10 = 46 ∧ index 1 100 = 420 ∧ index 1 1000 = 4159 := by
  decide

theorem shifted {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hc : a.Coprime b)
    (hh : (tower j:ℝ) ≤ log c) :
    log c < (1+ε) * log (radical (a*b*c)) := by
  let t := max (23026/1000:ℝ) (8*(1+ε)/(3*ε) - 1.7396)
  have ht : 23 ≤ t := le_trans (by norm_num) (le_max_left _ _)
  have ht' : 8/3 ≤ ε/(1+ε) * (t + 1.7396) := by
    have := le_max_right (23026/1000:ℝ) (8*(1+ε)/(3*ε) - 1.7396)
    change 8*(1+ε)/(3*ε) - 1.7396 ≤ t at this
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp this)
      (by positivity : 0 ≤ ε/(1+ε)))
    field_simp
    linarith
  have fit : Digits.cost (master t) ≤ (tower j:ℝ) := by
    apply master_fits ht (show 1 ≤ j from le_trans (by decide : 1 ≤ 38) hj.1)
    rw [max_eq_right (show (23026:ℝ)/1000 ≤ t from le_max_left _ _)]
    have lo : (38:ℝ) ≤ j := by exact_mod_cast hj.1
    have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show 0 ≤ 50 * (j:ℝ) by positivity)
    have hl' : 34.6573 * (j:ℝ) ≤ 50*j*log 2 := by linarith only [hl,lo]
    refine le_trans ?_ hl'
    unfold t
    rcases max_choice (23026/1000:ℝ) (8*(1+ε)/(3*ε) - 1.7396) with hu|hu <;> rw [hu]
    · linarith only [lo]
    · field_simp
      linarith only [hj.2]
  have hl := Shift.main ht (by positivity) ht' ha hb hs hc (fit.trans hh)
  have heq : 1 - ε/(1+ε) = 1/(1+ε) := by
    field_simp
    ring
  rwa [heq, one_div, inv_mul_lt_iff₀ (by positivity : 0 < 1+ε)] at hl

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

theorem enough {ε : ℝ} (he : 0 < ε) : ∃ j, Adequate ε j := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1440000 + 1235716*ε) / (346573*ε))
  refine ⟨max 38 n, le_max_left .., ?_⟩
  have hn' : (n:ℝ) ≤ ↑(max 38 n) := by exact_mod_cast le_max_right 38 n
  linarith only [(div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hn hn')]

theorem positive : Iut.ClassicalABC := by
  intro ε he
  obtain ⟨j,hj⟩ := enough he
  refine ⟨3 ^ tower j, ?_⟩
  intro a b c ha hb hab hs
  rw [Nat.radical_eq_prod_primeFactors]
  exact (uniform he hj ha hb hs hab).le

theorem signed : Iut.ClassicalABCInt :=
  Iut.classicalABCInt_of_nat positive

#print axioms positive
#print axioms signed
#print axioms strict
#print axioms uniform

end ABCHeight.Direct
