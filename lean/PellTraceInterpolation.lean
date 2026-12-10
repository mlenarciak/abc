import PellTraceSquareClass

namespace PellTraceInterpolation

open Polynomial Finset

/-- Over any commutative ring, the first `k` values of a polynomial of degree
below `k` determine whether all its values on natural arguments vanish. -/
theorem samples (R : Type*) [CommRing R] (P : R[X]) (k : ℕ)
    (hdeg : P.natDegree < k) (hs : ∀ i : ℕ, i < k → P.eval (i : R) = 0)
    (n : ℕ) : P.eval (n : R) = 0 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : R) P.eval n 0
  simp only [nsmul_one, zero_add] at h
  rw [h]
  apply sum_eq_zero
  intro j _
  suffices hj : ((fwdDiff (1 : R))^[j] P.eval) 0 = 0 by rw [hj, nsmul_zero]
  by_cases hj : j < k
  · rw [fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro i hi
    have hik : i < k := by have := mem_range.mp hi; omega
    simp [hs i hik]
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega : P.natDegree < j)]
    rfl

/-- After a shift by a nilpotent element, only the first `k` terms of the
Taylor expansion contribute to any value. -/
theorem nilpotent_samples (R : Type*) [CommRing R] (P : R[X]) (c h : R) (k : ℕ)
    (hk : 0 < k) (hn : h ^ k = 0)
    (hs : ∀ i : ℕ, i < k → P.eval (c + h * i) = 0) (n : ℕ) :
    P.eval (c + h * n) = 0 := by
  let Q : R[X] := ∑ j ∈ range k, C ((P.taylor c).coeff j * h^j) * X^j
  have he (z : R) : P.eval (c + h*z) = Q.eval z := by
    rw [add_comm, ← Polynomial.taylor_eval, Polynomial.eval_eq_sum_range]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← mul_assoc]
    apply sum_congr_of_eq_on_inter
    · intro j hj hjk
      have hkj : k ≤ j := by simpa using hjk
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkj
      simp [pow_add, hn]
    · intro j _ hj
      have hlt : (P.taylor c).natDegree < j := by simpa using hj
      simp [coeff_eq_zero_of_natDegree_lt hlt]
    · intros; rfl
  have hd : Q.natDegree < k := by
    apply lt_of_le_of_lt (b := k-1) _ (by omega)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)
  exact (he _).trans (samples R Q k hd (fun i hi => (he _).symm.trans (hs i hi)) n)

/-- The two nilpotence hypotheses used with the 256-step disks. -/
theorem power_two_zero (b k : ℕ) (hb : b ≤ k) : (2 : ZMod (2^b))^k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : (2 : ZMod (2^b))^b = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^b)
  rw [pow_add, h, zero_mul]

theorem even_nilpotent (b : ℕ) (a : ZMod (2^b)) : (2*a)^b = 0 := by
  rw [mul_pow, power_two_zero b b le_rfl, zero_mul]

theorem disk_step_nilpotent (b k : ℕ) (hb : b ≤ 8*k) : (256 : ZMod (2^b))^k = 0 := by
  have h : (256 : ZMod (2^b)) = 2^8 := by norm_num
  rw [h, ← pow_mul, power_two_zero b (8*k) hb]

section Implicit

variable {R : Type*} [CommRing R]

/-- Evaluate a polynomial first in its coefficient variable A and then at R. -/
noncomputable def atPair (p : (R[X])[X]) (a r : R) : R := (p.map (evalRingHom a)).eval r

private theorem atPair_subst (p : (R[X])[X]) (q : R[X]) (a : R) :
    (p.eval q).eval a = atPair p a (q.eval a) :=
  (Polynomial.eval_map_apply (evalRingHom a) q (p := p)).symm

/-- Each iteration of `y ↦ t + a g(y)` gains a factor of `a` on the
error to any fixed point, starting from an arbitrary value. -/
theorem iterate_dvd (g : R[X]) (a t x y : R) (hy : t+a*g.eval y = y) (n : ℕ) :
    a^n ∣ (fun z => t+a*g.eval z)^[n] x - y := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := (fun z => t+a*g.eval z)^[n] x
    obtain ⟨u, hu⟩ : a^n ∣ z-y := ih
    obtain ⟨v, hv⟩ := Polynomial.sub_dvd_eval_sub z y g
    refine ⟨u*v, ?_⟩
    rw [Function.iterate_succ_apply']
    change t+a*g.eval z-y = _
    calc
      _ = a*(g.eval z-g.eval y) := by linear_combination hy
      _ = _ := by rw [hv, hu, pow_succ]; ring

/-- Polynomial iteration in A constructs the implicit solution modulo a
nilpotent power. Its degree need not be bounded for the sampling theorem. -/
noncomputable def liftPoly (g : (R[X])[X]) (t : R) : ℕ → R[X]
  | 0 => 0
  | n+1 => C t + X * g.eval (liftPoly g t n)

private theorem liftPoly_eval (g : (R[X])[X]) (a t : R) (n : ℕ) :
    (liftPoly g t n).eval a = (fun z => t+a*atPair g a z)^[n] 0 := by
  induction n with
  | zero => simp [liftPoly]
  | succ n ih =>
    rw [liftPoly, Function.iterate_succ_apply']
    simp only [eval_add, eval_C, eval_mul, eval_X, atPair_subst, ih]

theorem implicit_value (g : (R[X])[X]) (a t y : R) (n : ℕ) (hn : a^n = 0)
    (hy : t+a*atPair g a y = y) : (liftPoly g t n).eval a = y := by
  have hd := iterate_dvd (g.map (evalRingHom a)) a t 0 y hy n
  rw [hn, zero_dvd_iff, sub_eq_zero] at hd
  exact (liftPoly_eval g a t n).trans hd

/-- Finite samples at actual roots of an implicit polynomial equation certify
vanishing on the whole residue class, including when its step is a zero divisor. -/
theorem implicit_disk (g f : (R[X])[X]) (t c h : R) (k n : ℕ) (hk : 0 < k)
    (hh : h^k = 0) (hn : ∀ i : ℕ, (c+h*i)^n = 0)
    (hs : ∀ i : ℕ, i < k → ∃ y : R,
      t+(c+h*i)*atPair g (c+h*i) y = y ∧ atPair f (c+h*i) y = 0)
    (i : ℕ) (y : R) (hy : t+(c+h*i)*atPair g (c+h*i) y = y) :
    atPair f (c+h*i) y = 0 := by
  let Q := liftPoly g t n
  have sample : ∀ j : ℕ, j < k → (f.eval Q).eval (c+h*j) = 0 := by
    intro j hj
    obtain ⟨r, hr, hf⟩ := hs j hj
    rw [atPair_subst, implicit_value g _ t r n (hn j) hr]
    exact hf
  have he := nilpotent_samples R (f.eval Q) c h k hk hh sample i
  rwa [atPair_subst, implicit_value g _ t y n (hn i) hy] at he

end Implicit

/-- Divisibility and a strict absolute bound force the auxiliary value to vanish. -/
theorem small_multiple (x m : ℤ) (hdiv : m ∣ x) (hsize : |x| < m) : x = 0 := by
  by_contra hx
  have hd : m ∣ |x| := by
    rcases le_total 0 x with h | h
    · simpa [abs_of_nonneg h] using hdiv
    · simpa [abs_of_nonpos h] using dvd_neg.mpr hdiv
  exact (not_le_of_gt hsize) (Int.le_of_dvd (abs_pos.mpr hx) hd)


/-- The factor left on removing R and one power of A from the trace. -/
def traceFactor {K : Type*} [CommRing K] (aSquared f : K) : K :=
  let h := aSquared*f^4
  (((h + (5*f+4))*h + (10*f^2+11*f+6))*h +
    (10*f^3+9*f^2+7*f+4))*h + (5*f^4+f^3+f^2+f+1)

theorem trace_decomposition {K : Type*} [CommRing K] (a r : K) :
    PellTraceSquareClass.traceValue a r = r+a*traceFactor (a^2) (1+a*r) := by
  unfold PellTraceSquareClass.traceValue PellTraceSquareClass.rows traceFactor
  dsimp
  ring

private noncomputable def traceFeedback (K : Type*) [CommRing K] : (K[X])[X] :=
  -traceFactor (K := (K[X])[X]) ((C (X : K[X]))^2) (1+C (X : K[X])*X)

private theorem feedback_eval {K : Type*} [CommRing K] (a r : K) :
    atPair (traceFeedback K) a r = -traceFactor (a^2) (1+a*r) := by
  simp [atPair, traceFeedback, traceFactor]

/-- The actual period-nine trace with a concrete 256-step disk over `ZMod (2^b)`.
A certificate is checked at `k` sample roots. Its conclusion applies to every root. -/
theorem trace_disk (b k : ℕ) (d t : ZMod (2^b)) (f : ((ZMod (2^b))[X])[X])
    (hk : 0 < k) (hb : b ≤ 8*k)
    (hs : ∀ j : ℕ, j < k → ∃ r : ZMod (2^b),
      PellTraceSquareClass.traceValue (2*d+256*j) r = t ∧ atPair f (2*d+256*j) r = 0)
    (i : ℕ) (y : ZMod (2^b)) (ht : PellTraceSquareClass.traceValue (2*d+256*i) y = t) :
    atPair f (2*d+256*i) y = 0 := by
  have fixed (a r : ZMod (2^b)) (h : PellTraceSquareClass.traceValue a r = t) :
      t+a*atPair (traceFeedback _) a r = r := by
    rw [feedback_eval, ← h, trace_decomposition]
    ring
  refine implicit_disk (traceFeedback _) f t (2*d) 256 k b hk (disk_step_nilpotent b k hb)
    ?_ ?_ i y (fixed _ _ ht)
  · intro j
    rw [show 2*d+256*(j : ZMod (2^b)) = 2*(d+128*j) by ring]
    exact even_nilpotent b _
  · intro j hj
    obtain ⟨r, hr, hf⟩ := hs j hj
    exact ⟨r, fixed _ _ hr, hf⟩

theorem zero_first {K : Type*} [CommRing K] (r : K) :
    PellTraceSquareClass.traceValue 0 r = r := by simp [trace_decomposition]

theorem trace_height (a r : ℤ) (ha : 0 < a) (hr : 0 < r) :
    a^25*r^16 < PellTraceSquareClass.traceValue a r := by
  let f := 1+a*r
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hrem : (a^2*f^4)^4 ≤ traceFactor (a^2) f := by
    apply sub_nonneg.mp
    unfold traceFactor
    ring_nf
    positivity
  have hf16 : (a*r)^16 ≤ f^16 :=
    pow_le_pow_left₀ (by positivity) (by dsimp [f]; omega) 16
  calc
    a^25*r^16 = a^9*(a*r)^16 := by ring
    _ ≤ a^9*f^16 := mul_le_mul_of_nonneg_left hf16 (by positivity)
    _ = a*(a^2*f^4)^4 := by ring
    _ ≤ a*traceFactor (a^2) f := mul_le_mul_of_nonneg_left hrem ha.le
    _ < PellTraceSquareClass.traceValue a r := by rw [trace_decomposition]; dsimp [f]; omega

theorem simultaneous_negation (a r : ℤ) :
    PellTraceSquareClass.traceValue (-a) (-r) = -PellTraceSquareClass.traceValue a r := by
  simp only [trace_decomposition]
  unfold traceFactor
  ring

private def signedScaled (g s : ℤ) : ℤ := -s + g*traceFactor g (1-s)

private theorem scaled_opposite (u v : ℤ) :
    u*PellTraceSquareClass.traceValue u (-v) = signedScaled (u^2) (u*v) := by
  rw [trace_decomposition]
  unfold signedScaled traceFactor
  ring

set_option maxHeartbeats 1500000 in
private theorem scaled_window (g s : ℤ) (hg : 4 ≤ g) (hs : 4 ≤ s) :
    g^5*(s^16-16*s^15) < signedScaled g s ∧ signedScaled g s < g^5*s^16 := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hg
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hs
  constructor <;> apply sub_pos.mp <;> unfold signedScaled traceFactor <;> ring_nf <;> positivity

/-- The trace with opposite digit signs lies in a one-sided window of relative
width 16/(uv). The scaled window uses only the variables `u²` and `uv`. -/
theorem opposite_sign_window (u v : ℤ) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    u^25*v^16-16*u^24*v^15 < PellTraceSquareClass.traceValue u (-v) ∧
      PellTraceSquareClass.traceValue u (-v) < u^25*v^16 := by
  have hu0 : 0 < u := by omega
  have hg : 4 ≤ u^2 := by simpa [pow_two] using mul_le_mul hu hu (by decide : (0:ℤ) ≤ 2) hu0.le
  have hs : 4 ≤ u*v := by simpa using mul_le_mul hu hv (by decide : (0:ℤ) ≤ 2) hu0.le
  have hw := scaled_window (u^2) (u*v) hg hs
  rw [← scaled_opposite] at hw
  constructor
  · apply (mul_lt_mul_iff_right₀ hu0).mp
    calc
      _ = (u^2)^5*((u*v)^16-16*(u*v)^15) := by ring
      _ < _ := hw.1
  · apply (mul_lt_mul_iff_right₀ hu0).mp
    calc
      _ < (u^2)^5*(u*v)^16 := hw.2
      _ = _ := by ring

theorem opposite_sign_box (u v l : ℤ) (hl : 2 ≤ l) (hu : l ≤ u) (hv : l ≤ v) :
    (l^2-16)*u^25*v^16 < l^2*PellTraceSquareClass.traceValue u (-v) := by
  have hlpos : 0 < l := by omega
  have hupos : 0 < u := by omega
  have hvpos : 0 < v := by omega
  have huv : l^2 ≤ u*v := by simpa [pow_two] using mul_le_mul hu hv hlpos.le hupos.le
  have hwin := (opposite_sign_window u v (by omega) (by omega)).1
  have hdiff : 0 ≤ (16*u^24*v^15)*(u*v-l^2) := mul_nonneg (by positivity) (sub_nonneg.mpr huv)
  have hs := mul_lt_mul_of_pos_left hwin (sq_pos_of_pos hlpos)
  linarith only [hs, hdiff]

theorem parity_four : ∀ a r : ZMod 4, PellTraceSquareClass.traceValue a r = 2 ↔
    (a = 0 ∧ r = 2) ∨ (a = 2 ∧ r = 0) := by decide

theorem zero_second_mod_seven : ∀ a : ZMod 7,
    PellTraceSquareClass.traceValue a 0 ≠ 5 := by decide

/-- The two sides of the height box give integer-only bounds for every
monomial, including those with a negative exponent after eliminating R. -/
theorem weight_upper (a r t hi i j e : ℕ) (h : a^25*r^16 ≤ t) (ha : a ≤ hi)
    (he : i*16 = 25*j+e) : (a^i*r^j)^16 ≤ t^j*hi^e := by
  calc
    (a^i*r^j)^16 = (a^25*r^16)^j*a^e := by
      simp only [mul_pow, ← pow_mul, he, pow_add, Nat.mul_comm j 16]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left ha _)

theorem weight_lower (a r t lo i j e : ℕ) (h : a^25*r^16 ≤ t) (ha : lo ≤ a)
    (he : 25*j = i*16+e) : (a^i*r^j)^16*lo^e ≤ t^j := by
  calc
    _ ≤ (a^i*r^j)^16*a^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    _ = (a^25*r^16)^j := by
      simp only [mul_pow, ← pow_mul, he, pow_add, Nat.mul_comm j 16]
      ac_rfl
    _ ≤ _ := Nat.pow_le_pow_left h _

set_option exponentiation.threshold 512 in
/-- The box used to bound every auxiliary monomial at the second trace. -/
theorem second_trace_upper :
    (26 : ℕ)*29^483*135270438^2 <
      (13*10^22)^25*135270438^16*(135270438^2-16) := by decide

end PellTraceInterpolation

#print axioms PellTraceInterpolation.trace_disk
#print axioms PellTraceInterpolation.opposite_sign_window
