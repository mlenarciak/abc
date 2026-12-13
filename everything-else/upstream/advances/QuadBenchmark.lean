module

public import QuadGap
import Mathlib.Tactic.LinearCombination
import all OAI.NumberTheory.ABC.Rational.ProbesMain

/-! A joint bound on arbitrary moving square and cube divisors. -/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational Probes

/-- The numerical height bound absorbs the radical of every
13²·29^(2n), including n=0. -/
theorem benchmark_joint {n m : ℕ} (hm : 10^16 ≤ m)
    (hH : cutoff m ≤ log (1+169*29^(2*n):ℕ)) :
    loss (1+169*29^(2*n))/(13*ratio (order m)) + second (1+169*29^(2*n))/32 <
      (601/50)*log (1+169*29^(2*n):ℕ)/(m:ℝ) := by
  let b := 169*29^(2*n)
  have hb : 1 ≤ b := by change 0 < b; unfold b; positivity
  have hr : radical b ≤ 377 := by
    unfold b
    rw [radical_eq,show (169:ℕ)=13^2 by decide]
    apply Nat.le_of_dvd (by decide : 0 < 377)
    refine UniqueFactorizationMonoid.radical_mul_dvd.trans ?_
    change _ ∣ 13*29
    exact Nat.mul_dvd_mul
      (UniqueFactorizationMonoid.radical_pow_dvd.trans UniqueFactorizationMonoid.radical_dvd_self)
      (UniqueFactorizationMonoid.radical_pow_dvd.trans UniqueFactorizationMonoid.radical_dvd_self)
  have hr' : log (radical b) ≤ 377 := (Real.log_le_log
      (Nat.cast_pos.mpr (radical_pos b)) (Nat.cast_le.mpr hr)).trans (by
        push_cast
        exact Real.log_le_self (by norm_num))
  have hh := any_side ⟨1,b,1+b,Nat.one_pos,hb,rfl,Nat.coprime_one_left b⟩ 2 hm hH
  change 0+loss (1+b)/(13*ratio (order m)) + second (1+b)/32 <
    1/2*log (radical (1*b)) + 12*log (1+b:ℕ)/(m:ℝ) at hh
  rw [one_mul,zero_add] at hh
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 10000 ≤ log (1+b:ℕ)/(m:ℝ) := (le_div_iff₀ hm').mpr (high hm hH)
  change loss (1+b)/(13*ratio (order m)) + second (1+b)/32 < (601/50)*log (1+b:ℕ)/(m:ℝ)
  simp only [div_eq_mul_inv] at hh hx ⊢
  linarith only [hh,hx,hr']

/-- The divisors may share arbitrarily many prime factors. -/
theorem benchmark_joint_powers {n d e m : ℕ} (hm : 10^16 ≤ m)
    (hH : cutoff m ≤ log (1+169*29^(2*n):ℕ))
    (hd : d^2 ∣ 1+169*29^(2*n)) (he : e^3 ∣ 1+169*29^(2*n)) :
    log d/(13*ratio (order m)) + log e/32 <
      (601/50)*log (1+169*29^(2*n):ℕ)/(m:ℝ) :=
  lt_of_le_of_lt (add_le_add
    (div_le_div_of_nonneg_right (square_charge (by positivity) hd) (mul_nonneg (by norm_num) (ratio_pos hm).le))
    (div_le_div_of_nonneg_right (cube_charge (by positivity) he) (by positivity)))
    (benchmark_joint hm hH)

theorem benchmark_joint_powerful {n d e m : ℕ} (hm : 10^16 ≤ m)
    (hH : cutoff m ≤ log (1+169*29^(2*n):ℕ))
    (hd : d ∣ 1+169*29^(2*n)) (he : e ∣ 1+169*29^(2*n))
    (hd' : (radical d)^2 ∣ d) (he' : (radical e)^3 ∣ e) :
    (log d/2)/(13*ratio (order m)) + (log e/3)/32 <
      (601/50)*log (1+169*29^(2*n):ℕ)/(m:ℝ) := by
  refine lt_of_le_of_lt ?_ (benchmark_joint hm hH)
  exact add_le_add
    (div_le_div_of_nonneg_right (by linarith only [powerful_charge (by positivity) hd hd'])
      (mul_nonneg (by norm_num) (ratio_pos hm).le))
    (div_le_div_of_nonneg_right (by linarith only [cubeful_charge (by positivity) he he'])
      (by positivity))

theorem benchmark_loss {n m : ℕ} (hm : 10^16 ≤ m)
    (hH : cutoff m ≤ log (1+169*29^(2*n):ℕ)) :
    loss (1+169*29^(2*n)) < 157*ratio (order m)*log (1+169*29^(2*n):ℕ)/(m:ℝ) := by
  let N := 1+169*29^(2*n)
  have hk := ratio_pos hm
  have hn : 0 < N := by unfold N; positivity
  have h := benchmark_joint hm hH
  have he : 0 ≤ second N/32 := div_nonneg (second_nonneg hn) (by positivity)
  have hh := (div_lt_iff₀ (by positivity : 0 < 13*ratio (order m))).mp
    (lt_of_le_of_lt (le_add_of_nonneg_right he) h)
  have hh' : 0 ≤ ratio (order m)*log N/(m:ℝ) :=
    div_nonneg (mul_nonneg hk.le (log_natCast_nonneg N)) (by positivity)
  change loss N < (601/50)*log N/(m:ℝ)*(13*ratio (order m)) at hh
  change loss N < 157*ratio (order m)*log N/(m:ℝ)
  simp only [div_eq_mul_inv] at hh hh' ⊢
  linarith only [hh,hh']

theorem benchmark_square {n d m : ℕ} (hm : 10^16 ≤ m)
    (hH : cutoff m ≤ log (1+169*29^(2*n):ℕ)) (hd : d^2 ∣ 1+169*29^(2*n)) :
    log d < 157*ratio (order m)*log (1+169*29^(2*n):ℕ)/(m:ℝ) :=
  (square_charge (by positivity) hd).trans_lt (benchmark_loss hm hH)

theorem benchmark_powerful {n d m : ℕ} (hm : 10^16 ≤ m)
    (hH : cutoff m ≤ log (1+169*29^(2*n):ℕ)) (hd : d ∣ 1+169*29^(2*n))
    (hp : (radical d)^2 ∣ d) :
    log d < 314*ratio (order m)*log (1+169*29^(2*n):ℕ)/(m:ℝ) := by
  linear_combination powerful_charge (by positivity) hd hp + 2*benchmark_loss hm hH

#print axioms benchmark_joint
#print axioms benchmark_joint_powers
#print axioms benchmark_joint_powerful
#print axioms benchmark_square
#print axioms benchmark_powerful
end ABCHeight.Quad
