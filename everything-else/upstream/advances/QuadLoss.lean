module

public import QuadForm
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.ABC.Rational.ProbesGrouping
import Mathlib.Tactic.LinearCombination
import all OAI.NumberTheory.ABC.Rational.ProbesMain

/-! Charges for prime powers, the grouping overhead and inversion of the cutoff. -/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational Probes Finset

def cutoff (m : ℕ) := exp (exp (145*10^30*(m:ℝ)^54))

def loss (n : ℕ) := log n - log (radical n)

lemma radical_eq (n : ℕ) : radical n = UniqueFactorizationMonoid.radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  rfl

theorem loss_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ loss n := by
  rw [loss,radical_eq]
  exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
    (Nat.cast_le.mpr (Nat.radical_le_self_iff.mpr hn.ne')))

theorem loss_mono {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : loss d ≤ loss n := by
  obtain ⟨k,rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_mul_pos_right hn
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  unfold loss
  rw [radical_eq,radical_eq]
  have h : UniqueFactorizationMonoid.radical (d*k) ≤
      UniqueFactorizationMonoid.radical d * k := by
    refine (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos d) (Nat.radical_pos k))
        UniqueFactorizationMonoid.radical_mul_dvd).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hk.ne')
  have hp := Nat.radical_pos d
  have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _)) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hl
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  linarith only [hl]

theorem square_charge {n d : ℕ} (hn : 0 < n) (hd : d^2 ∣ n) : log d ≤ loss n := by
  have h : 0 < d^2 := Nat.pos_of_dvd_of_pos hd hn
  have h' : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  refine le_trans ?_ (loss_mono hn hd)
  have hlo := loss_nonneg h'
  rw [loss,radical_eq,UniqueFactorizationMonoid.radical_pow d (by decide : 2 ≠ 0),
    Nat.cast_pow,Real.log_pow]
  rw [loss,radical_eq] at hlo
  push_cast
  linarith only [hlo]

theorem powerful_charge {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hp : (radical d)^2 ∣ d) : log d ≤ 2*loss n := by
  have hd' := Nat.pos_of_dvd_of_pos hd hn
  have h := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (radical_pos d) 2))
    (Nat.cast_le.mpr (Nat.le_of_dvd hd' hp))
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  have hh := loss_mono hn hd
  unfold loss at *
  linarith only [hh,h]

lemma high {m : ℕ} {H : ℝ} (hm : 10^16 ≤ m) (hH : cutoff m ≤ H) :
    10000*(m:ℝ) ≤ H := by
  have hm' : (10:ℝ)^16 ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ (m:ℝ) := by linarith only [hm']
  have le_exp (x : ℝ) : x ≤ exp x := by linarith only [add_one_le_exp x]
  refine le_trans ?_ ((le_exp (145*10^30*(m:ℝ)^54)).trans ((le_exp _).trans hH))
  linarith only [hm',le_self_pow₀ hm1 (by decide : 54 ≠ 0)]

def second (n : ℕ) := loss (n / radical n)

lemma radical_dvd (n : ℕ) : radical n ∣ n := by
  rw [radical_eq]
  exact UniqueFactorizationMonoid.radical_dvd_self

lemma stripped (n : ℕ) : radical n * (n / radical n) = n :=
  Nat.mul_div_cancel' (radical_dvd n)

lemma stripped_pos {n : ℕ} (hn : 0 < n) : 0 < n / radical n :=
  Nat.pos_of_mul_pos_left (show 0 < radical n * (n / radical n) by rw [stripped]; exact hn)

lemma stripped_log {n : ℕ} (hn : 0 < n) : log (n / radical n:ℕ) = loss n := by
  have hh := congrArg (fun z : ℕ => log z) (stripped n)
  have := stripped_pos hn
  have := radical_pos n
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hh
  unfold loss
  linarith only [hh]

lemma second_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ second n :=
  loss_nonneg (stripped_pos hn)

lemma rad_log_mono {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    log (radical d) ≤ log (radical n) := by
  rw [radical_eq,radical_eq]
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.radical_pos _)
      (UniqueFactorizationMonoid.radical_dvd_radical hd hn.ne')))

variable {E n : ℕ}

/-- The second layer contributes one copy of each grouped factor at index at least two. -/
def mark (x : Fin E) : ℕ := if 1 < powIdx x then 1 else 0

def firstLayer (G : Factors E n) := ∏ x, G.g x
def nextLayer (G : Factors E n) := ∏ x, G.g x ^ mark x

lemma firstLayer_pos (G : Factors E n) : 0 < firstLayer G :=
  prod_pos fun x _ => G.pos x

lemma firstLayer_log (G : Factors E n) : log (firstLayer G) = ∑ x, log (G.g x) := by
  rw [firstLayer,Nat.cast_prod,Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (G.pos x).ne')]

lemma radical_le_first (G : Factors E n) : radical n ∣ radical (firstLayer G) := by
  have hh : n ∣ firstLayer G ^ E := by
    conv_lhs => rw [← G.prod_pow]
    rw [firstLayer,← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro x _
    exact pow_dvd_pow _ (powIdx_le x)
  rw [radical_eq,radical_eq]
  exact (UniqueFactorizationMonoid.radical_dvd_radical hh
      (pow_pos (firstLayer_pos G) _).ne').trans UniqueFactorizationMonoid.radical_pow_dvd

lemma next_dvd_first (G : Factors E n) : nextLayer G ∣ firstLayer G := by
  unfold nextLayer firstLayer
  apply Finset.prod_dvd_prod_of_dvd
  intro x _
  unfold mark
  split <;> simp

lemma next_dvd_stripped (G : Factors E n) : nextLayer G ∣ n / radical n := by
  have hh : firstLayer G * nextLayer G ∣ n := by
    conv_rhs => rw [← G.prod_pow]
    rw [firstLayer,nextLayer,← Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro x _
    rw [← pow_succ']
    refine pow_dvd_pow _ ?_
    have := powIdx_pos x
    unfold mark
    split <;> omega
  have hr := (radical_le_first G).trans (radical_dvd _)
  have hd := (Nat.mul_dvd_mul_right hr (nextLayer G)).trans hh
  apply Nat.dvd_of_mul_dvd_mul_left (radical_pos n)
  rwa [stripped]

lemma next_overhead (G : Factors E n) (hn : 0 < n) :
    ∑ x, (mark x:ℝ)*log (G.g x) ≤ log (radical (n / radical n)) + log n / E := by
  have h₁ := loss_mono (firstLayer_pos G) (next_dvd_first G)
  have h₂ := rad_log_mono (stripped_pos hn) (next_dvd_stripped G)
  have h₃ := Real.log_le_log (Nat.cast_pos.mpr (radical_pos n))
    (Nat.cast_le.mpr (Nat.le_of_dvd (radical_pos _) (radical_le_first G)))
  unfold loss at h₁
  rw [← G.log_prod mark]
  change log (nextLayer G) ≤ _
  rw [firstLayer_log] at h₁
  linarith only [h₁,h₂,h₃,G.overhead]

lemma second_grouping (G : Factors E n) (hn : 0 < n) :
    second n - 2*log n/E ≤
      ∑ x, ((powIdx x:ℝ)-1-mark x)*log (G.g x) := by
  simp only [sub_mul,one_mul,sum_sub_distrib,G.sum_log]
  rw [second,loss,stripped_log hn,loss,mul_div_assoc]
  linarith only [G.overhead,next_overhead G hn]

#print axioms second_grouping

variable {d : ℕ}

lemma stripped_dvd (hd : d ∣ n) : d / radical d ∣ n / radical n := by
  obtain ⟨k,rfl⟩ := hd
  apply Nat.dvd_of_mul_dvd_mul_left (radical_pos (d*k))
  rw [stripped]
  have hr : radical (d*k) ∣ radical d * k := by
    rw [radical_eq,radical_eq]
    exact UniqueFactorizationMonoid.radical_mul_dvd.trans
      (Nat.mul_dvd_mul_left _ UniqueFactorizationMonoid.radical_dvd_self)
  refine (Nat.mul_dvd_mul_right hr (d / radical d)).trans ?_
  rw [mul_right_comm,stripped]

lemma second_mono (hn : 0 < n) (hd : d ∣ n) : second d ≤ second n :=
  loss_mono (stripped_pos hn) (stripped_dvd hd)

theorem cube_charge (hn : 0 < n) (hd : d^3 ∣ n) : log d ≤ second n := by
  refine square_charge (stripped_pos hn) (dvd_trans ?_ (stripped_dvd hd))
  apply Nat.dvd_of_mul_dvd_mul_left (radical_pos (d^3))
  rw [stripped]
  have hr : radical (d^3) ∣ d := by
    rw [radical_eq]
    exact UniqueFactorizationMonoid.radical_pow_dvd.trans
      UniqueFactorizationMonoid.radical_dvd_self
  exact (Nat.mul_dvd_mul_right hr (d^2)).trans (by rw [show d^3=d*d^2 by ring])

theorem cubeful_charge (hn : 0 < n) (hd : d ∣ n) (hp : (radical d)^3 ∣ d) :
    log d ≤ 3*second n := by
  have hd' := Nat.pos_of_dvd_of_pos hd hn
  have h := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (radical_pos d) 3))
    (Nat.cast_le.mpr (Nat.le_of_dvd hd' hp))
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  have hg := second_mono hn hd
  have hl := rad_log_mono hd' (Nat.div_dvd_of_dvd (radical_dvd d))
  unfold second at hg
  rw [loss,stripped_log hd',loss] at hg
  unfold second
  linarith only [h,hg,hl]

#print axioms cube_charge
#print axioms cubeful_charge

def scale (H : ℝ) : ℝ := (log (log H)/(145*10^30))^((54:ℝ)⁻¹)

theorem scale_pow {H : ℝ} (h : 1 ≤ log H) : scale H ^ (54:ℕ) = log (log H)/(145*10^30) := by
  simpa [scale] using Real.rpow_inv_natCast_pow
    (div_nonneg (log_nonneg h) (by norm_num : (0:ℝ) ≤ 145*10^30)) (show (54:ℕ) ≠ 0 by decide)

/-- Round down the height scale. This preserves the cutoff and costs
less than a factor of 1.00001 on the error term. -/
theorem choose {H : ℝ} (hH : cutoff (10^16) ≤ H) :
    ∃ m : ℕ, 10^16 ≤ m ∧ cutoff m ≤ H ∧ (m:ℝ) ≤ scale H ∧
      (order m:ℝ) ≤ 1+log (scale H) ∧ H/(m:ℝ) ≤ (100001/100000)*(H/scale H) := by
  have hp : 0 < H := (exp_pos _).trans_le hH
  unfold cutoff at hH
  rw [← le_log_iff_exp_le hp] at hH
  have h₁ : 1 ≤ log H := (one_le_exp (by positivity)).trans hH
  have hlog : 0 < log H := zero_lt_one.trans_le h₁
  rw [← le_log_iff_exp_le hlog] at hH
  have hy : 0 ≤ scale H := Real.rpow_nonneg (div_nonneg (log_nonneg h₁) (by norm_num)) _
  have hmin : ((10^16:ℕ):ℝ) ≤ scale H := by
    refine (pow_le_pow_iff_left₀ (by positivity) hy (by decide : (54:ℕ) ≠ 0)).mp ?_
    rw [scale_pow h₁,le_div_iff₀' (by norm_num : (0:ℝ) < 145*10^30)]
    exact hH
  let m := ⌊scale H⌋₊
  have hm : 10^16 ≤ m := Nat.le_floor hmin
  have hm' : (10:ℝ)^16 ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith only [hm']
  have hlo : (m:ℝ) ≤ scale H := Nat.floor_le hy
  have hhi : scale H < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m,hm,?_,hlo,?_,?_⟩
  · rw [cutoff,← le_log_iff_exp_le hp,← le_log_iff_exp_le hlog,
      ← le_div_iff₀' (by norm_num : (0:ℝ) < 145*10^30),← scale_pow h₁]
    exact pow_le_pow_left₀ hm0.le hlo _
  · linarith only [(order_data hm).2.1,Real.log_le_log hm0 hlo]
  · have hy' := hm0.trans_le hlo
    rw [← mul_div_assoc,div_le_div_iff₀ hm0 hy']
    have hx : scale H ≤ (100001/100000)*(m:ℝ) := by linarith only [hhi,hm']
    linarith only [mul_le_mul_of_nonneg_left hx hp.le]

end ABCHeight.Quad
