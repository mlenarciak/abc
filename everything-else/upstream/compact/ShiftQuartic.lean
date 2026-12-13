import ShiftABC

/-! Any pair of coprime positive integers. The factor four in the radical
estimate is absorbed by the auxiliary slope, at unchanged tower index. -/

namespace ABCHeight.Shift

open Real TwoNorms.Benchmark Digits WeightedABC

open UniqueFactorizationMonoid in
/-- Uniform in parity. The squarefree kernel is used only in the last factor. -/
theorem quartic_radical {r s : ℕ} (hs : 0 < s) (h : s < r) :
    ((radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) ≤ 4 * (r:ℝ)^4 * W r s := by
  let T := (r-s)*(r+s)
  let V := r^2+s^2
  let F := r^4+s^4
  have hr : 0 < r := hs.trans h
  have ht : 0 < T := by
    have : 0 < r-s := by omega
    dsimp [T]
    positivity
  have hv : 0 < V := by dsimp [V]; positivity
  have hf : 0 < F := by dsimp [F]; positivity
  have eq : r^8-s^8=T*V*F := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
    dsimp [T,V,F]
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left (by omega) 8)]
    ring
  have hd : s^8*(r^8-s^8)*r^8 ∣ ((r*s*T)*V*F)^8 := by
    refine ⟨(T*V*F)^7,?_⟩
    rw [eq]
    ring
  have hh := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical hd (by positivity))
  rw [radical_pow _ (by decide : 8 ≠ 0)] at hh
  have hJ : radical (r*s*T) = J r s := by unfold J T; congr 1; ring
  have hb : radical (s^8*(r^8-s^8)*r^8) ≤ J r s * V * radical F := by
    refine hh.trans ((Nat.le_of_dvd (by positivity) radical_mul_dvd).trans ?_)
    apply Nat.mul_le_mul_right
    rw [← hJ]
    exact (Nat.le_of_dvd (by positivity) radical_mul_dvd).trans
      (Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hv.ne'))
  have hv' : V ≤ 2*r^2 := by dsimp [V]; have := Nat.pow_le_pow_left h.le 2; omega
  have hf' : F ≤ 4*r^4 := by dsimp [F]; have := Nat.pow_le_pow_left h.le 4; omega
  have hroot : ((radical F:ℕ):ℝ) ≤ 2*(r:ℝ)^2*Real.sqrt (D r s) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul]
    exact_mod_cast (TriangleKernel.square_bound hf).trans (Nat.mul_le_mul_right (D r s) hf')
  calc
    _ ≤ (J r s:ℝ)*(V:ℝ)*(radical F:ℕ) := by exact_mod_cast hb
    _ ≤ (J r s:ℝ)*(2*(r:ℝ)^2)*(2*(r:ℝ)^2*Real.sqrt (D r s)) := by
      gcongr
      exact_mod_cast hv'
    _ = _ := by unfold W; ring

private lemma cost_large {t : ℝ} (ht : 23 ≤ t) :
    16000*(clock t)^2 ≤ cost (master t) := by
  obtain ⟨hc, hc', _⟩ := cost_range (master_ge t)
  have hs : 1 ≤ (master t:ℝ) := by linarith only [master_ge t]
  have h₁ : clock t ≤ 2*(master t:ℝ) := by
    unfold clock
    linarith only [master_log t, log_le_self (master_pos t).le, master_ge t]
  refine le_trans ?_ (hc'.trans ((log_le_self (log_pos hc).le).trans
    (log_le_self (zero_lt_one.trans hc).le)))
  linarith only [pow_le_pow_left₀ (clock_pos ht).le h₁ 2,
    pow_le_pow_right₀ hs (by decide : 2 ≤ 54),
    show 0 ≤ (master t:ℝ)^2 by positivity]

private lemma shrink {t δ : ℝ} (ht : 23 ≤ t) (hδ : 0 < δ)
    (h : 64/3 ≤ δ*(t+1.7395)) :
    let α := 1/(1000*(clock t)^2)
    0 < (δ-α)/8 ∧ 8/3 ≤ (δ-α)/8*(t+1.7396) := by
  let α := 1/(1000*(clock t)^2)
  have hc := clock_pos ht
  have ha : 0 < α := by unfold α; positivity
  have h₀ : 10 ≤ δ*clock t := by unfold clock; linarith only [h,hδ]
  have h₁ : α*clock t ≤ δ/10000 := by
    unfold α
    field_simp
    linarith only [h₀]
  have h₂ : α*(t+1.7396) ≤ δ/10000 :=
    (mul_le_mul_of_nonneg_left (by unfold clock; linarith) ha.le).trans h₁
  have h₃ : 8/3 ≤ (δ-α)/8*(t+1.7396) := by linarith only [h,h₂]
  exact ⟨pos_of_mul_pos_left (by linarith only [h₃] : 0 < (δ-α)/8*(t+1.7396))
    (by linarith only [ht]), h₃⟩

theorem quartic_all {t δ : ℝ} (ht : 23 ≤ t) (hδ : 0 < δ)
    (h : 64/3 ≤ δ*(t+1.7395))
    {r s : ℕ} (hs : 0 < s) (hr : s < r) (cop : r.Coprime s)
    (hex : W r s ≤ (r:ℝ)^(4-δ)) :
    8*log r < cost (master t) := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans hr)
  have he : s^8 < r^8 := Nat.pow_lt_pow_left hr (by decide)
  have ha : s^8 + (r^8-s^8) = r^8 := by omega
  have hc : Nat.Coprime (s^8) (r^8-s^8) := by
    apply Nat.coprime_self_add_right.mp
    rw [ha]
    exact (cop.symm.pow_left 8).pow_right 8
  by_contra! hbig
  have hL : cost (master t) ≤ log (r^8 : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    exact hbig
  let α := 1/(1000*(clock t)^2)
  obtain ⟨hpos,hbudget⟩ := shrink ht hδ h
  have hR := main ht hpos hbudget (pow_pos hs 8)
    (show 0 < r^8-s^8 by omega) ha hc hL
  have hrad : 0 < ((UniqueFactorizationMonoid.radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos _)
  have hc' := Real.log_le_log hrad ((quartic_radical hs hr).trans
    (mul_le_mul_of_nonneg_left hex (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_rpow hr0] at hc'
  rw [Nat.radical_eq_prod_primeFactors] at hc'
  rw [Nat.cast_pow, Real.log_pow] at hR
  unfold OAI.NumberTheory.ABC.radical at hR
  simp only [Nat.cast_ofNat, id_eq] at hc' hR
  have hα : 2 ≤ α*log r := by
    unfold α
    rw [one_div_mul_eq_div, le_div_iff₀ (by have := clock_pos ht; positivity)]
    linarith only [hbig, cost_large ht]
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  unfold α at hα
  exact hR.not_ge (hc'.trans (by linarith only [hα,h4]))

theorem quartic_all_532 {r s : ℕ} (hs : 0 < s) (hr : s < r) (cop : r.Coprime s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 532:ℝ) :=
  (quartic_all (by norm_num : (23:ℝ) ≤ 339.60) (by norm_num) (by norm_num)
    hs hr cop hex).trans_le cost_532

/-- The denominator square factor may move freely. -/
theorem quartic_decomposition {t δ : ℝ} (ht : 23 ≤ t) (hδ : 0 < δ)
    (h : 64/3 ≤ δ*(t+1.7395)) {r s d y : ℕ} (hs : 0 < s) (hr : s < r)
    (cop : r.Coprime s) (eq : r^4 + s^4 = d*y^2)
    (hH : cost (master t) ≤ 8*log r) :
    (r:ℝ)^(8-2*δ) < (J r s:ℝ)^2 * d := by
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans hr)
  have he : 0 < r^4 + s^4 := by positivity
  have hd : 0 < d := by
    by_contra! h
    rw [eq, Nat.eq_zero_of_le_zero h, zero_mul] at he
    omega
  obtain ⟨z,hz,hf⟩ := FreshFactor.repr d
  have hsf : D r s = FreshFactor.sf d := by
    apply FreshFactor.kernel_of_repr (z := y*z) he hf
    rw [mul_pow, mul_assoc, hz, eq, mul_comm]
  have hD : D r s ≤ d :=
    hsf.trans_le (Nat.le_of_dvd hd ⟨z^2, by rw [mul_comm, hz]⟩)
  have hw : (r:ℝ)^(4-δ) < W r s :=
    lt_of_not_ge (fun hx => (quartic_all ht hδ h hs hr cop hx).not_ge hH)
  have hh := pow_lt_pow_left₀ hw (by positivity) (by decide : 2 ≠ 0)
  rw [← Real.rpow_mul_natCast hr₀.le, Nat.cast_ofNat, W, mul_pow, Real.sq_sqrt (by positivity),
    show (4-δ)*2 = 8-2*δ by ring] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hD) (sq_nonneg _))

#print axioms quartic_decomposition
#print axioms quartic_all
#print axioms quartic_all_532

end ABCHeight.Shift
