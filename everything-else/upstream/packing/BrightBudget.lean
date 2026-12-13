import Mathlib

/-!
# Sharp lower bounds from a family of height budgets

For every sufficiently large dimension n one needs a primitive triple
with logarithmic defect at least 2n−log 2 and height at most
n²(log n)²/q. Statements here apply to any such family. For packing
base D one can take every q < 2/D. No upper abc estimate is assumed.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  sum : a + b = c
  prim : Nat.Coprime a b

def Triple.H (t : Triple) : ℝ := log t.c

def Triple.R (t : Triple) : ℝ := log ((radical (t.a * t.b * t.c) : ℕ) : ℝ)

def Triple.E (t : Triple) : ℝ := t.H - t.R

lemma Triple.c_big (t : Triple) : 1 < t.c := by
  rw [← t.sum]
  have := t.ha
  have := t.hb
  omega

lemma Triple.R_pos (t : Triple) : 0 < t.R := by
  have h : t.c ≤ t.a * t.b * t.c := Nat.le_mul_of_pos_left _ (Nat.mul_pos t.ha t.hb)
  apply log_pos
  exact_mod_cast Nat.one_lt_radical_iff.mpr (t.c_big.trans_le h)

lemma Triple.E_lt (t : Triple) : t.E < t.H := sub_lt_self _ t.R_pos

def Window (q : ℝ) (n : ℕ) (t : Triple) : Prop :=
  q * t.H ≤ (n : ℝ) ^ 2 * log n ^ 2 ∧ 2 * (n : ℝ) - log 2 ≤ t.E

def Budgets (q : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ t : Triple, Window q n t

lemma cost_limit :
    Tendsto (fun u : ℝ => u * log (1 / u) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h

lemma scale_limit {q : ℝ} (hq : 0 < q) :
    Tendsto (fun u : ℝ => ⌊q / (u * log (1 / u) ^ 2)⌋₊) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun u : ℝ => log (1 / u)) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def] using tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hp : Tendsto (fun u : ℝ => u * log (1 / u) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨cost_limit, ?_⟩
    filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_gt_atTop 0)]
      with u hu hl
    have hu' : 0 < u := hu
    exact mul_pos hu' (sq_pos_of_pos hl)
  simpa only [Function.comp_def, div_eq_mul_inv] using
    tendsto_nat_floor_atTop.comp ((tendsto_inv_nhdsGT_zero.comp hp).const_mul_atTop hq)

/-- The lower estimate holds for every sufficiently small positive `u`.
The conclusion is deliberately a witness, so no boundedness hypothesis
on the supremum defining the abc multiplier is needed. -/
theorem Budgets.forward {q b : ℝ} (h : Budgets q) (hq : 0 < q) (hb : b < q) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ t : Triple,
      b < u * log (1 / u) ^ 2 * (t.H - (1 + u) * t.R) := by
  have hw : Tendsto (fun u : ℝ => log (1 / u)) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def] using tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hs := scale_limit hq
  have hl := (cost_limit.mul_const (1 + log 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) * (1 + log 2) < q - b by linarith))
  filter_upwards [self_mem_nhdsWithin, hw.eventually (eventually_gt_atTop (q + 1)),
    hs.eventually h, hs.eventually (eventually_ge_atTop 1), hl] with u hu hw ht hn hl
  have hu' : 0 < u := hu
  let W := log (1 / u)
  let d := u * W ^ 2
  let n := ⌊q / d⌋₊
  change q + 1 < W at hw
  change 1 ≤ n at hn
  change d * (1 + log 2) < q - b at hl
  obtain ⟨t, hH, hE⟩ := ht
  change q * t.H ≤ (n : ℝ) ^ 2 * log n ^ 2 at hH
  change 2 * (n : ℝ) - log 2 ≤ t.E at hE
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw' : 0 < W := by linarith
  have hd : 0 < d := mul_pos hu' (sq_pos_of_pos hw')
  have hf : (n : ℝ) * d ≤ q := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hf' : q < ((n : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hnw : log n ≤ W := by
    have hh : q < W ^ 2 := by nlinarith
    have hl' : (n : ℝ) * u ≤ 1 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw')
      simpa only [one_mul, mul_assoc] using (hf.trans hh.le)
    exact log_le_log (by linarith : 0 < (n : ℝ)) ((le_div_iff₀ hu').mpr hl')
  have hc : u * t.H ≤ (n : ℝ) := by
    apply le_of_mul_le_mul_left _ hq
    have hw2 := pow_le_pow_left₀ (log_nonneg hn') hnw 2
    calc
      q * (u * t.H) = u * (q * t.H) := by ring
      _ ≤ u * ((n : ℝ) ^ 2 * log n ^ 2) := mul_le_mul_of_nonneg_left hH hu'.le
      _ ≤ u * ((n : ℝ) ^ 2 * W ^ 2) := by gcongr
      _ = ((n : ℝ) * d) * n := by dsimp [d]; ring
      _ ≤ q * n := mul_le_mul_of_nonneg_right hf (by positivity)
  have hE' : 0 < t.E := by linarith [log_two_lt_d9]
  have hscore : (n : ℝ) - log 2 ≤ t.H - (1 + u) * t.R := by
    have := mul_pos hu' hE'
    unfold Triple.E at hE this
    linarith
  refine ⟨t, ?_⟩
  change b < d * _
  exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left hscore hd.le)

/-- For the inverse problem use the floor of log m. This keeps both the
dimension and its logarithm on the correct side of the budget. -/
theorem Budgets.inverse {q b : ℝ} (h : Budgets q) (hb : 0 < b) (hbq : b < q) :
    ∀ᶠ m : ℝ in atTop, ∃ t : Triple,
      b < log m * log (log m) ^ 2 * ((t.H - log m) / t.R - 1) := by
  have hq := hb.trans hbq
  have hf := (tendsto_nat_floor_atTop (α := ℝ)).comp tendsto_log_atTop
  have hc : Tendsto (fun m : ℝ => (q - b) * (⌊log m⌋₊ : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hf).const_mul_atTop (sub_pos.mpr hbq)
  filter_upwards [hf.eventually h, hf.eventually (eventually_ge_atTop 2),
    hc.eventually (eventually_gt_atTop (q * (1 + log 2))),
    tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with m ht hn hbig hM
  let M := log m
  let n := ⌊M⌋₊
  change 2 ≤ n at hn
  change 1 < M at hM
  change q * (1 + log 2) < (q - b) * (n : ℝ) at hbig
  obtain ⟨t, hH, hE⟩ := ht
  change q * t.H ≤ (n : ℝ) ^ 2 * log n ^ 2 at hH
  change 2 * (n : ℝ) - log 2 ≤ t.E at hE
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hM' : (n : ℝ) ≤ M := Nat.floor_le (by linarith)
  have hM'' : M < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnlog : log n ≤ log M := log_le_log (by linarith) hM'
  have hnlog0 : 0 ≤ log n := log_nonneg (by linarith)
  have hscale : 0 < M * log M ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (log_pos hM))
  have hR : q * t.R ≤ (M * log M ^ 2) * n := by
    have hE' : t.R < t.H := by unfold Triple.E at hE; linarith [log_two_lt_d9]
    calc
      q * t.R ≤ q * t.H := mul_le_mul_of_nonneg_left hE'.le hq.le
      _ ≤ (n : ℝ) ^ 2 * log n ^ 2 := hH
      _ ≤ ((n : ℝ) * M) * log M ^ 2 := by rw [sq]; gcongr
      _ = _ := by ring
  have hall : b * (n : ℝ) < q * (t.H - M - t.R) := by
    unfold Triple.E at hE
    have he : (n : ℝ) - (1 + log 2) ≤ t.H - M - t.R := by linarith
    linarith [mul_le_mul_of_nonneg_left he hq.le]
  refine ⟨t, ?_⟩
  change b < M * log M ^ 2 * ((t.H - M) / t.R - 1)
  rw [div_sub_one t.R_pos.ne', ← mul_div_assoc, lt_div_iff₀ t.R_pos]
  apply lt_of_mul_lt_mul_left _ hq.le
  calc
    q * (b * t.R) = b * (q * t.R) := by ring
    _ ≤ b * ((M * log M ^ 2) * n) := mul_le_mul_of_nonneg_left hR hb.le
    _ = M * log M ^ 2 * (b * n) := by ring
    _ < M * log M ^ 2 * (q * (t.H - M - t.R)) := mul_lt_mul_of_pos_left hall hscale
    _ = _ := by ring

/-- Arbitrarily large-height witnesses for any coefficient below
4√q. Splitting at H = n² avoids an asymptotic inversion of √H/log H. -/
theorem Budgets.extreme {q A : ℝ} (h : Budgets q) (hq : 0 < q)
    (hA : 0 < A) (ha : A < 4 * √q) (B : ℝ) :
    ∃ t : Triple, B < t.H ∧ A * √t.H / log t.H < t.E := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hc := hn.const_mul_atTop (show 0 < 4 * √q - A by linarith)
  obtain ⟨n, ⟨t, hH, hE⟩, hn', hb, hl, hgap⟩ :=
    (h.and ((hn.eventually (eventually_gt_atTop 1)).and
      ((hn.eventually (eventually_gt_atTop B)).and
      (((tendsto_log_atTop.comp hn).eventually (eventually_gt_atTop A)).and
       (hc.eventually (eventually_gt_atTop (2 * √q * log 2))))))).exists
  change A < log (n : ℝ) at hl
  change (1 : ℝ) < n at hn'
  change B < (n : ℝ) at hb
  have hpn : 0 < (n : ℝ) := by linarith
  have hEn : (n : ℝ) < t.E := by linarith [log_two_lt_d9]
  have hHn := hEn.trans t.E_lt
  have hlH := log_lt_log hpn hHn
  have hE0 := hpn.trans hEn
  have hl0 := hA.trans hl
  refine ⟨t, hb.trans hHn, (div_lt_iff₀ (hl0.trans hlH)).mpr ?_⟩
  by_cases hu : t.H ≤ (n : ℝ) ^ 2
  · have hs : √t.H ≤ (n : ℝ) := sqrt_le_iff.mpr ⟨hpn.le, hu⟩
    calc
      A * √t.H ≤ A * n := mul_le_mul_of_nonneg_left hs hA.le
      _ < A * t.E := mul_lt_mul_of_pos_left hEn hA
      _ < log t.H * t.E := mul_lt_mul_of_pos_right (hl.trans hlH) hE0
      _ = _ := by ring
  have hlg := log_lt_log (sq_pos_of_pos hpn) (lt_of_not_ge hu)
  rw [Real.log_pow] at hlg
  push_cast at hlg
  have hsq : √q * √t.H ≤ (n : ℝ) * log n := by
    rw [← sqrt_mul hq.le]
    exact sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow]; exact hH⟩
  have hc' : A * (n : ℝ) < 2 * √q * t.E := by
    have := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * √q by positivity)
    linarith
  apply lt_of_mul_lt_mul_left _ (sqrt_nonneg q)
  calc
    √q * (A * √t.H) = A * (√q * √t.H) := by ring
    _ ≤ A * ((n : ℝ) * log n) := mul_le_mul_of_nonneg_left hsq hA.le
    _ = (A * n) * log n := by ring
    _ < (2 * √q * t.E) * log n := mul_lt_mul_of_pos_right hc' hl0
    _ = (√q * t.E) * (2 * log n) := by ring
    _ < (√q * t.E) * log t.H := mul_lt_mul_of_pos_left hlg (by positivity)
    _ = _ := by ring

/-- The non-logarithmic form of the extreme-triple conclusion. -/
theorem Budgets.large_ratio {q A : ℝ} (h : Budgets q) (hq : 0 < q)
    (hA : 0 < A) (ha : A < 4 * √q) (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (A * √(log t.c) / log (log t.c)) < (t.c : ℝ) := by
  obtain ⟨t, ht, hE⟩ := h.extreme hq hA ha B
  refine ⟨t, ht, ?_⟩
  have hp := Nat.radical_pos (t.a * t.b * t.c)
  have hc : 0 < t.c := by have := t.c_big; omega
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp]
  unfold Triple.E Triple.H Triple.R at hE
  linarith

/-- A sharp constant is approached strictly from below. -/
def Family (ρ : ℝ) : Prop := ∀ q : ℝ, 0 < q → q < ρ → Budgets q

private lemma liminf_of_rates {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ b : ℝ, 0 < b → b < ρ → ∀ᶠ x in l, b < f x) :
    (ρ : EReal) ≤ liminf (fun x => (f x : EReal)) l := by
  by_contra! hbad
  obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real hbad
  have hyρ : y < ρ := by exact_mod_cast hy'
  obtain ⟨b, hb, hbρ⟩ := exists_between (max_lt hρ hyρ)
  have he : (b : EReal) ≤ liminf (fun x => (f x : EReal)) l := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [h b (lt_of_le_of_lt (le_max_left _ _) hb) hbρ] with x hx
    exact EReal.coe_le_coe hx.le
  exact hy.not_ge ((EReal.coe_le_coe ((le_max_right _ _).trans hb.le)).trans he)

def Triple.ratio (t : Triple) (s : ℝ) : ℝ :=
  (t.c : ℝ) / ((radical (t.a * t.b * t.c) : ℕ) : ℝ) ^ s

lemma Triple.log_ratio (t : Triple) (s : ℝ) :
    log (t.ratio s) = t.H - s * t.R := by
  have hp := Nat.radical_pos (t.a * t.b * t.c)
  have hc : 0 < t.c := by have := t.c_big; omega
  unfold Triple.ratio Triple.H Triple.R
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by positivity)]

lemma Triple.ratio_pos (t : Triple) (s : ℝ) : 0 < t.ratio s := by
  have hp := Nat.radical_pos (t.a * t.b * t.c)
  have hc : 0 < t.c := by have := t.c_big; omega
  unfold Triple.ratio
  positivity

/-- Applies to the optimal multiplier and to every real-valued majorant.
The extended real liminf allows divergence to positive infinity. -/
theorem Family.forward {ρ : ℝ} (h : Family ρ) (hρ : 0 < ρ)
    (K : ℝ → ℝ) (hK : ∀ s : ℝ, 1 < s → ∀ t : Triple, t.ratio s ≤ K s) :
    (ρ : EReal) ≤ liminf
      (fun u : ℝ => ((u * log (1 / u) ^ 2 * log (K (1 + u)) : ℝ) : EReal))
      (𝓝[>] 0) := by
  refine liminf_of_rates hρ ?_
  intro b hb hbρ
  obtain ⟨q, hbq, hqρ⟩ := exists_between hbρ
  have hq := hb.trans hbq
  filter_upwards [self_mem_nhdsWithin, (h q hq hqρ).forward hq hbq] with u hu ht
  have hu' : 0 < u := hu
  obtain ⟨t, ht⟩ := ht
  have he := log_le_log (t.ratio_pos _) (hK (1 + u) (by linarith) t)
  rw [t.log_ratio] at he
  exact ht.trans_le (mul_le_mul_of_nonneg_left he (by positivity))

/-- The matching inverse statement, valid for every majorant of
the least admissible exponent with a prescribed positive multiplier. -/
theorem Family.inverse {ρ : ℝ} (h : Family ρ) (hρ : 0 < ρ)
    (s : ℝ → ℝ)
    (hs : ∀ m : ℝ, 0 < m → ∀ t : Triple, (t.H - log m) / t.R ≤ s m) :
    (ρ : EReal) ≤ liminf
      (fun m : ℝ => ((log m * log (log m) ^ 2 * (s m - 1) : ℝ) : EReal)) atTop := by
  refine liminf_of_rates hρ ?_
  intro b hb hbρ
  obtain ⟨q, hbq, hqρ⟩ := exists_between hbρ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (h q (hb.trans hbq) hqρ).inverse hb hbq] with m hm ht
  obtain ⟨t, ht⟩ := ht
  have hl := log_pos hm
  exact ht.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub (hs m (by linarith) t) (le_refl 1)) (by positivity))

theorem Family.large_ratio {ρ A : ℝ} (h : Family ρ) (hA : 0 < A)
    (ha : A < 4 * √ρ) (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (A * √(log t.c) / log (log t.c)) < (t.c : ℝ) := by
  have ha' : A / 4 < √ρ := by linarith
  have hρ : 0 < ρ := sqrt_pos.mp (by linarith)
  have hd : (A / 4) ^ 2 < ρ := by
    simpa only [sq_sqrt hρ.le] using pow_lt_pow_left₀ ha' (by positivity) (by decide : 2 ≠ 0)
  obtain ⟨q, hq, hqρ⟩ := exists_between hd
  have hp : 0 < q := lt_of_le_of_lt (sq_nonneg _) hq
  have hs : A / 4 < √q := (lt_sqrt (by positivity)).mpr hq
  exact (h q hp hqρ).large_ratio hp hA (by linarith) B

end BrightABC
