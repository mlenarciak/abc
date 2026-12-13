import BrightMonomial
import BrightData16

/-!
# A log-convex sequence of costs for sixteen blocks

Each of the finitely many parameters is an exact decimal. After the
sixteenth term we use the constant ratio 3/4.
-/

noncomputable section

open Real
namespace BrightABC.Quantile.Quartic

set_option maxHeartbeats 3000000

def initial : ℕ → ℝ
  | 0 => 1.000000000000
  | 1 => 0.021520710738
  | 2 => 0.000728220522
  | 3 => 0.000113148648
  | 4 => 0.000031028075
  | 5 => 0.000011444071
  | 6 => 0.000005075739
  | 7 => 0.000002555599
  | 8 => 0.000001411816
  | 9 => 0.000000836646
  | 10 => 0.000000524295
  | 11 => 0.000000343586
  | 12 => 0.000000233704
  | 13 => 0.000000163915
  | 14 => 0.000000118123
  | 15 => 0.000000087057
  | 16 => 0.000000065238
  | _ => 0

def r (i : ℕ) : ℝ :=
  if i ≤ 16 then initial i else initial 16 * (3/4) ^ (i-16)

lemma tail (i : ℕ) (hi : 16 ≤ i) : r (i+1) = 3/4 * r i := by
  rcases hi.eq_or_lt with h | h
  · subst i
    norm_num [r, initial]
  rw [r, r, ite_eq_right (by omega), ite_eq_right (by omega),
    show i+1-16 = (i-16)+1 by omega, pow_succ]
  ring

lemma r_pos (i : ℕ) : 0 < r i := by
  by_cases h : i ≤ 16
  · interval_cases i <;> norm_num [r, initial]
  rw [r, ite_eq_right h]
  exact mul_pos (by norm_num [initial]) (by positivity)

lemma r_mono : Antitone r := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases h : 16 ≤ i
  · rw [tail i h]
    linarith [r_pos i]
  interval_cases i <;> norm_num [r, initial]

lemma r_convex (i : ℕ) : (r (i+1)) ^ 2 ≤ r i * r (i+2) := by
  by_cases h : 16 ≤ i
  · rw [tail (i+1) (by omega), tail i h]
    exact le_of_eq (by ring)
  interval_cases i <;> norm_num [r, initial]

def weights : Compress.Weight where
  r := r
  Z := 1.022416163486
  pos := r_pos
  zero := by norm_num [r, initial]
  mono := r_mono
  add := Mass.convex_mul r_pos (by norm_num [r, initial]) r_convex
  sum := Mass.tail_sum r_pos tail (by norm_num [Finset.sum_range_succ, r, initial])

def a : Fin 16 → ℝ :=
  ![0.021048879728,
   0.000712254644,
   0.000110667919,
   0.000030347799,
   0.000011193165,
   0.000004964455,
   0.000002499568,
   0.000001380862,
   0.000000818302,
   0.000000512800,
   0.000000336053,
   0.000000228580,
   0.000000160321,
   0.000000115533,
   0.000000085148,
   0.000000063807]

def rho : Fin 16 → ℝ :=
  ![0.281358016322,
   0.053319250146,
   0.021036272217,
   0.011017265660,
   0.006691125105,
   0.004456177877,
   0.003161992096,
   0.002350196754,
   0.001809198519,
   0.001432199265,
   0.001159399610,
   0.000956199781,
   0.000800799871,
   0.000679799921,
   0.000583599950,
   0.000505199967]

lemma a_pos (i : Fin 16) : 0 < a i := by
  fin_cases i <;> norm_num [a]

lemma rho_pos (i : Fin 16) : 0 < rho i := by
  fin_cases i <;> norm_num [rho]

lemma rho_lt (i : Fin 16) : rho i < 1 := by
  fin_cases i <;> norm_num [rho]

lemma separation (i : Fin 16) : rho i ^ 2 * (1 + 2 * a i) ^ 2 < 4 * a i * (1 + a i) := by
  fin_cases i <;> norm_num [rho, a]

end BrightABC.Quantile.Quartic
