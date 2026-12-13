import BrightCongruence

/-!
# From prime counts to the determinant bound

The only PNT input used below is that π(⌊x⌋) log x / x tends to 1.
The floor, inversion to the nth prime, exceptional small primes,
log-factorial saving, and rounded congruence modulus are handled here.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

def PrimeCountInput : Prop :=
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1)

def PrimeSlope : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ n : ℕ in atTop,
    (Nat.nth Nat.Prime n : ℝ) ≤ a * n * log n

def oddPrime (i : ℕ) := Nat.nth Nat.Prime (i + 1)

def primes (n : ℕ) := (Finset.range n).image oddPrime

lemma oddPrime_strict : StrictMono oddPrime :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (strictMono_id.add_const 1)

@[simp] lemma primes_card (n : ℕ) : (primes n).card = n := by
  rw [primes, Finset.card_image_of_injOn oddPrime_strict.injective.injOn, Finset.card_range]

lemma primes_prime (n : ℕ) : PrimeSet (primes n) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact Nat.prime_nth_prime _

lemma primes_odd (n p : ℕ) (hp : p ∈ primes n) : Odd p := by
  apply (primes_prime n p hp).odd_of_ne_two
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  unfold oddPrime
  have := Nat.add_two_le_nth_prime (i + 1)
  omega

lemma log_power_small (k : ℕ) :
    Tendsto (fun x : ℝ => log x ^ k / x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero

lemma log_cutoff {a d : ℝ} (ha : 0 < a) (hd : 1 < d) :
    ∀ᶠ n : ℕ in atTop, log (a * n * log n) ≤ d * log n := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := tendsto_log_atTop.comp hn
  have hs : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (log_power_small 1).comp hl
  have ht : Tendsto (fun n : ℕ => (log a + log (log n)) / log n) atTop (𝓝 0) := by
    simpa only [add_div, Function.comp_def, zero_add] using
      (hl.const_div_atTop (log a)).add hs
  filter_upwards [hn.eventually (eventually_gt_atTop 1),
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < d - 1 by linarith))] with n hn ht
  have hl' := log_pos hn
  have hn' : 0 < (n : ℝ) := by linarith
  rw [Real.log_mul (by positivity) hl'.ne', Real.log_mul ha.ne' hn'.ne']
  have := (div_lt_iff₀ hl').mp ht
  linarith

theorem PrimeCountInput.slope (h : PrimeCountInput) : PrimeSlope := by
  intro a ha
  have ha' : 0 < a := by linarith
  obtain ⟨d, hd, hda⟩ := exists_between ha
  have hd' : 0 < d := by linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (hn.const_mul_atTop ha').atTop_mul_atTop₀ (tendsto_log_atTop.comp hn)
  have hp := h.comp ht
  filter_upwards [hn.eventually (eventually_gt_atTop 1), log_cutoff ha' hd,
    hp.eventually (lt_mem_nhds (show d / a < 1 by
      exact (div_lt_one ha').mpr hda))] with n hn hl hc
  let x := a * (n : ℝ) * log n
  let N := Nat.primeCounting ⌊x⌋₊
  have hn' : 0 < (n : ℝ) := by linarith
  have hl' := log_pos hn
  have hx : 0 < x := by unfold x; positivity
  change d / a < (N : ℝ) * log x / x at hc
  have hc' : (n : ℝ) * (d * log n) < (N : ℝ) * log x := by
    calc
      _ = d / a * x := by unfold x; field_simp
      _ < _ := (lt_div_iff₀ hx).mp hc
  have hN : n < N := by
    by_contra! hle
    apply hc'.not_ge
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (N : ℝ))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hle : (N : ℝ) ≤ n) (by positivity))
  have hN' : Nat.nth Nat.Prime n < ⌊x⌋₊ + 1 := Nat.nth_lt_of_lt_count hN
  have hN'' : Nat.nth Nat.Prime n ≤ ⌊x⌋₊ := by omega
  exact (show (Nat.nth Nat.Prime n : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hN'').trans
    (Nat.floor_le hx.le)

lemma PrimeSlope.uniform (h : PrimeSlope) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range n,
      (oddPrime i : ℝ) ≤ a * (i + 1 : ℝ) * log n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h a ha)
  have ha' : 0 < a := by linarith
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop ha'
  filter_upwards [hl.eventually (eventually_ge_atTop (Nat.nth Nat.Prime N : ℝ))]
    with n hn i hi
  change (Nat.nth Nat.Prime N : ℝ) ≤ a * log n at hn
  have him := Finset.mem_range.mp hi
  by_cases hlarge : N ≤ i + 1
  · have hm := hN (i + 1) hlarge
    have hg : log ((i : ℝ) + 1) ≤ log n :=
      log_le_log (by positivity) (by exact_mod_cast him : (i : ℝ) + 1 ≤ n)
    push_cast at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  · have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show i + 1 ≤ N by omega)
    have hc : (oddPrime i : ℝ) ≤ (Nat.nth Nat.Prime N : ℝ) := by exact_mod_cast hm
    refine hc.trans (hn.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right ha'.le (by simp)) (log_natCast_nonneg n)

/-- The linear saving normally obtained via Stirling. A one-line
logarithmic tangent estimate at each step suffices. -/
lemma sum_log_le (n : ℕ) :
    (∑ i ∈ Finset.range n, log ((i : ℝ) + 1)) ≤
      ((n : ℝ) + 1) * log n + 1 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    by_cases hz : n = 0
    · simp [hz]
    have hn : 0 < (n : ℝ) := by positivity
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hs := log_le_sub_one_of_pos (div_pos hn hp)
    rw [Real.log_div hn.ne' hp.ne'] at hs
    have hg := mul_le_mul_of_nonneg_right hs hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hg
    linarith

def logVolume (s : Finset ℕ) : ℝ :=
  ((modulus s : ℝ) - 1) * log 2 + 3 * log s.card + ∑ p ∈ s, log (log p)

lemma theta_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 < (n : ℝ))
    (h : ∀ i ∈ Finset.range n, (oddPrime i : ℝ) ≤ a * (i + 1 : ℝ) * log n) :
    theta (primes n) ≤ ((n : ℝ) + 1) * log n + 1 - n +
      (n : ℝ) * log (a * log n) := by
  have hl := log_pos hn
  unfold theta primes
  rw [Finset.sum_image oddPrime_strict.injective.injOn]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (log ((i : ℝ) + 1) + log (a * log n)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hp : 0 < (oddPrime i : ℝ) := by exact_mod_cast (Nat.prime_nth_prime (i + 1)).pos
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact log_le_log hp (by linarith [h i hi])
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add_left (sum_log_le n) _

lemma sum_log_log_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 < (n : ℝ))
    (h : ∀ i ∈ Finset.range n, (oddPrime i : ℝ) ≤ a * (i + 1 : ℝ) * log n)
    (hcut : log (a * n * log n) ≤ a * log n) :
    (∑ p ∈ primes n, log (log p)) ≤ (n : ℝ) * log (a * log n) := by
  have hl := log_pos hn
  unfold primes
  rw [Finset.sum_image oddPrime_strict.injective.injOn]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, log (a * log n) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hp : 1 < (oddPrime i : ℝ) := by exact_mod_cast (Nat.prime_nth_prime (i + 1)).one_lt
      apply log_le_log (log_pos hp)
      have him : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
      refine (log_le_log (by linarith : 0 < (oddPrime i : ℝ)) ((h i hi).trans ?_)).trans hcut
      gcongr
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma log_volume_pre {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 < (n : ℝ))
    (h : ∀ i ∈ Finset.range n, (oddPrime i : ℝ) ≤ a * (i + 1 : ℝ) * log n)
    (hcut : log (a * n * log n) ≤ a * log n) :
    logVolume (primes n) ≤ (n : ℝ) * (1 + log n + 2 * log (a * log n))
      + 4 * log n + 1 := by
  have hm := modulus_upper (primes n)
  rw [primes_card] at hm
  rw [logVolume, primes_card]
  linarith [theta_le ha hn h, sum_log_log_le ha hn h hcut]

lemma absorb_log {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 4 * log n + 1 ≤ n * d := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht : Tendsto (fun n : ℕ => (4 * log n + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_div, mul_div_assoc] using
      (((log_power_small 1).comp hn).const_mul 4).add (hn.const_div_atTop 1)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds hd)] with n hn ht
  rw [mul_comm _ d]
  exact ((div_lt_iff₀ hn).mp ht).le

lemma log_volume_bound (h : PrimeSlope) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop, logVolume (primes n) ≤
      ((n : ℝ) + 1) * log (exp 1 * a ^ 3 * n * log n ^ 2) := by
  have ha' : 0 < a := by linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hn).eventually (eventually_gt_atTop 1),
    h.uniform ha, log_cutoff ha' ha, absorb_log (log_pos ha)]
    with n hn hl hu hcut herr
  change 1 < log (n : ℝ) at hl
  have hn' : 0 < (n : ℝ) := by linarith
  have hl' := log_pos hn
  have hll := log_pos hl
  have hs := log_pos ha
  have he := log_volume_pre ha' hn hu hcut
  rw [Real.log_mul ha'.ne' hl'.ne'] at he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
    Real.log_mul (by positivity) (by positivity), log_exp, Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- Upper bound on the determinant before taking its (card+1)-st root. -/
def volume (s : Finset ℕ) : ℝ :=
  (2 : ℝ) ^ (modulus s - 1) * (s.card : ℝ) ^ 3 * ∏ p ∈ s, log p

lemma modulus_pos {s : Finset ℕ} (hne : s.Nonempty) : 0 < modulus s := by
  have ht : 0 ≤ theta s := Finset.sum_nonneg fun p _ => log_natCast_nonneg p
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  by_contra! h
  have he : modulus s = 0 := by omega
  have hm := modulus_lower s
  rw [he, Nat.cast_zero, zero_mul] at hm
  linarith

lemma volume_pos {s : Finset ℕ} (hs : PrimeSet s) (hne : s.Nonempty) :
    0 < volume s := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hl : 0 < ∏ p ∈ s, log p :=
    Finset.prod_pos fun p hv => log_pos (by exact_mod_cast (hs p hv).one_lt)
  unfold volume
  positivity

lemma log_volume_eq {s : Finset ℕ} (hs : PrimeSet s) (hne : s.Nonempty) :
    log (volume s) = logVolume s := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hl : ∀ p ∈ s, 0 < log p := fun p hv =>
    log_pos (by exact_mod_cast (hs p hv).one_lt)
  have hm := modulus_pos hne
  unfold volume logVolume
  rw [Real.log_mul (by positivity) (Finset.prod_pos hl).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun p hp => (hl p hp).ne'), Nat.cast_sub hm]
  norm_num

theorem PrimeSlope.root_bound (h : PrimeSlope) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop, (volume (primes n)) ^ (1 / ((n : ℝ) + 1)) ≤
      exp 1 * a ^ 3 * n * log n ^ 2 := by
  filter_upwards [log_volume_bound h ha,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)]
      with n he hn
  have hs := primes_prime n
  have hn' : 0 < (n : ℝ) := by linarith
  have ha' : 0 < a := by linarith
  have hl := log_pos hn
  have hne : (primes n).Nonempty := Finset.card_pos.mp (by
    rw [primes_card]
    exact_mod_cast hn')
  have hp := volume_pos hs hne
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hp, log_volume_eq hs hne, one_div, inv_mul_le_iff₀ (by positivity)]
  exact he

end BrightABC
