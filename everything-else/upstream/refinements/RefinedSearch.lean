import RefinedABC
import BenchmarkSearch
import WeightedSearch

/-! Integer-valued inner tower indices for the shorter searches. -/
namespace ABCHeight.Refined
open Real TwoNorms.Benchmark Powers WeightedABC

def quarticIndex (p q : ℕ) : ℕ :=
  max 40 ((12862000*q - 1) / (346573*p) + 1)

theorem index_one_sixteenth : quarticIndex 1 16 = 594 := by decide

private theorem index_bound_real {p q : ℕ} (hp : 0 < p) :
    59 * max ((23026:ℝ)/1000) (109/5 * q/p - 48/125) + 2074/100 ≤
      50 * (quarticIndex p q : ℝ) * log 2 := by
  let m := quarticIndex p q
  have hm : 40 ≤ m := le_max_left _ _
  have hm' : (40:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 12862000*q ≤ m*(346573*p) := by
    have hu : (12862000*q - 1)/(346573*p) < m := by
      unfold m quarticIndex
      omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 346573*p)).mp hu
    omega
  have hn : (12862000:ℝ) * q ≤ m*(346573*p) := by exact_mod_cast hh
  have he : (346573:ℝ)/10000 * m ≤ 50 * (m:ℝ) * log 2 := by
    linarith only [mul_le_mul_of_nonneg_left (show (346573:ℝ)/500000 ≤ log 2 by
      linarith [Real.log_two_gt_d9]) (show 0 ≤ (m:ℝ) by positivity)]
  have hp0 : 0 < (p:ℝ) := by positivity
  apply le_trans _ he
  rcases max_choice ((23026:ℝ)/1000) (109/5 * q/p - 48/125) with hx|hx <;> rw [hx]
  · linarith only [hm']
  · field_simp
    linarith only [hn,hp0]

theorem quartic_region {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {r s : ℕ} (hrs : Allowed r s) (hex : W r s ≤ (r:ℝ)^(4-(p:ℝ)/q)) :
    r^8 < 3 ^ tower (quarticIndex p q) := by
  let t := max ((23026:ℝ)/1000) (109/5 * q/p - 48/125)
  have ht : 23 ≤ t := le_trans (by norm_num) (le_max_left _ _)
  have hb : 109/5 - 48/125*((p:ℝ)/q) ≤ ((p:ℝ)/q)*t := by
    rw [show (109:ℝ)/5 - 48/125*((p:ℝ)/q) = ((p:ℝ)/q)*(109/5*q/p - 48/125) by
      field_simp]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hc : Digits.cost (master t) ≤ (tower (quarticIndex p q):ℝ) := by
    apply Digits.master_fits ht
    rw [max_eq_right (show (23026:ℝ)/1000 ≤ t from le_max_left _ _)]
    exact index_bound_real hp
  have hl := (weighted ht (by positivity) hb hrs hex).trans_le hc
  have hr : 0 < r := hrs.1.trans hrs.2.1
  have h3 : 1 ≤ log 3 := by linarith [Real.log_three_gt_d9]
  have hh : log ((r:ℝ)^8) < log ((3:ℝ)^tower (quarticIndex p q)) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    exact hl.trans_le (le_mul_of_one_le_right (by positivity) h3)
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh

def quarticSearch (p q : ℕ) : Finset (ℕ × ℕ) :=
  searchUpTo p q (3 ^ ((tower (quarticIndex p q) + 7) / 8))

theorem quartic_exact {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (r s : ℕ) : (r, s) ∈ quarticSearch p q ↔
      Allowed r s ∧ W r s < (r : ℝ) ^ (4 - (p : ℝ) / q) := by
  let m := quarticIndex p q
  rw [quarticSearch, searchUpTo_spec hq]
  refine ⟨fun h => h.2, fun ⟨ha, hexc⟩ => ⟨?_, ha, hexc⟩⟩
  have H := quartic_region hp hq ha hexc.le
  apply lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _)
  rw [← pow_mul]
  exact H.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3)
    (by change tower m ≤ (tower m + 7) / 8 * 8; omega))

theorem benchmark_exact (j p : ℕ) :
    (j,p) ∈ completeSearch (tower 40) ↔
      p.Prime ∧ p^2 ∣ 169 * (29^(227+256*j))^2 + 1 ∧ (29^(227+256*j))^3 ≤ p^4 := by
  rw [completeSearch, mem_searchRows]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb := benchmark (b := 227+256*j) (h := p) h.2
  omega

#print axioms index_one_sixteenth
#print axioms quartic_region
#print axioms quartic_exact
#print axioms benchmark_exact
end ABCHeight.Refined
