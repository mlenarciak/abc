import PellTraceSquareClass

namespace PellThirteenWords

open PellTraceSquareClass

section Polynomial

variable {K : Type*} [CommRing K]

def digit (x : K) : Matrix (Fin 2) (Fin 2) K := !![x, 1; 1, 0]

/-- Inserting two regular digits 1 removes the two adjacent negative digits. -/
theorem sign_identity (a b c d : K) :
    digit (a-1) * digit 1 * digit (b-1) * digit (c-1) * digit 1 * digit (d-1) =
      digit a * digit (-b) * digit (-c) * digit d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [digit] <;> ring

def half (a f : K) : Matrix (Fin 2) (Fin 2) K :=
  digit (a-1) * digit 1 * digit (a*f^3-1) * digit (a*f-1) * digit 1 * digit (a*f^2-1)

/-- The regular half-word has exactly the continuant entries of the signed branch. -/
theorem half_entries (a f : K) :
    half a f = !![(rows a (-f)).1.1, (rows a (-f)).1.2;
                   (rows a (-f)).2.1, (rows a (-f)).2.2] := by
  unfold half
  rw [sign_identity]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [digit, rows] <;> ring

def P (a f : K) : K := (rows a (-f)).1.1^2 + (rows a (-f)).1.2^2

def D (a f : K) : K :=
  (rows a (-f)).1.1*(rows a (-f)).2.1 + (rows a (-f)).1.2*(rows a (-f)).2.2

def C (a f : K) : K := (rows a (-f)).2.1^2 + (rows a (-f)).2.2^2

theorem gram_matrix (a f : K) :
    half a f * (half a f).transpose = !![P a f, D a f; D a f, C a f] := by
  rw [half_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, P, D, C] <;> ring

theorem gram_det (a f : K) : P a f*C a f - (D a f)^2 = 1 := by
  unfold P D C rows
  dsimp
  ring

def center (a v : K) : K := a*(a*v-1)^4-v

/-- The prescribed last digit satisfies the integer Pell-row equation. -/
theorem center_row (a v : K) :
    center a v*D a (a*v-1) + C a (a*v-1) = P a (a*v-1)*(a*v-1)^4 := by
  unfold center P D C rows
  dsimp
  ring

/-- The signed trace of Note 64 is exactly the trace of the regular digit word. -/
theorem signed_trace (a v : K) :
    center a v*P a (a*v-1) + 2*D a (a*v-1) = traceValue a (-v) := by
  unfold traceValue center P D
  rw [show 1+a*(-v) = -(a*v-1) by ring]
  dsimp
  ring

theorem pell_row (a v t : K) (ht : 2*t = center a v) :
    (t*P a (a*v-1)+D a (a*v-1))^2+1 = (t^2+(a*v-1)^4)*(P a (a*v-1))^2 := by
  have hr := center_row a v
  rw [← ht] at hr
  linear_combination P a (a*v-1)*hr - gram_det a (a*v-1)

/-- Conjugating one continued-fraction period by its integer part gives
the matrix with positive fixed point √m. -/
theorem period_matrix (p d c m t : K) (hm : 2*t*d+c = p*(m-t^2)) :
    digit t * !![p, d; d, c] * !![1, t; 0, 1] = !![t*p+d, m*p; p, t*p+d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [digit] <;> ring_nf
  linear_combination hm

end Polynomial

section Bounds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- All six digits are positive on this box. The least denominator is attained
at the all-ones half-word. The last estimate supplies the relative size bound. -/
theorem gram_bounds (a f : ℤ) (ha : 2 ≤ a) (hf : 1 ≤ f) :
    233 ≤ P a f ∧ 0 ≤ D a f ∧ D a f < P a f ∧ a*f^4 < P a f ∧
      a^8*f^12 ≤ 16*P a f := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ha
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first | apply sub_nonneg.mp | apply sub_pos.mp
  all_goals try unfold P
  all_goals try unfold D
  all_goals
    unfold rows
    dsimp
    ring_nf
    positivity

private theorem base_pos (a v : ℤ) (ha : 2 ≤ a) (hv : 1 ≤ v) : 1 ≤ a*v-1 := by
  have h := mul_le_mul ha hv (by omega : (0 : ℤ) ≤ 1) (by omega : 0 ≤ a)
  omega

theorem center_bounds (a v : ℤ) (ha : 2 ≤ a) (hv : 1 ≤ v) :
    0 < center a v ∧ center a v < P a (a*v-1) := by
  constructor
  · obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ha
    obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hv
    unfold center
    ring_nf
    positivity
  · have h := (gram_bounds a (a*v-1) ha (base_pos a v ha hv)).2.2.2.1
    unfold center
    omega

/-- The integer part is correct and the period ends in its unique largest
digit whenever both parameters are positive even integers. -/
theorem last_digit_bounds (a v : ℤ) (ha : 2 ≤ a) (hv : 2 ≤ v) :
    (a*v-1)^4 < center a v+1 ∧ a*(a*v-1)^3-1 < center a v := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ha
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hv
  constructor <;> apply sub_pos.mp <;> unfold center <;> ring_nf <;> positivity

/-- A row of the same regular word and an arbitrary integer part t has
the same doubled integer part modulo its denominator. -/
theorem center_congruence (a v t m : ℤ)
    (hrow : 2*t*D a (a*v-1)+C a (a*v-1) = P a (a*v-1)*m) :
    P a (a*v-1) ∣ 2*t-center a v := by
  refine ⟨(2*t-center a v)*C a (a*v-1) - D a (a*v-1)*(m-(a*v-1)^4), ?_⟩
  linear_combination -(2*t-center a v)*gram_det a (a*v-1) -
    D a (a*v-1)*(hrow - center_row a v)

private theorem twice_floor_lt (p d t : ℤ) (hp : 233 ≤ p) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hsize : (t*p+d)^3 ≤ 13^3*p^4) : 2*t < p := by
  have hp0 : 0 < p := by omega
  have hcube : t^3 ≤ 13^3*p := by
    apply (mul_le_mul_iff_left₀ (pow_pos hp0 3)).mp
    calc
      t^3*p^3 = (t*p)^3 := by ring
      _ ≤ (t*p+d)^3 := pow_le_pow_left₀ (mul_nonneg ht hp0.le) (by omega) 3
      _ ≤ 13^3*p^4 := hsize
      _ = 13^3*p*p^3 := by ring
  by_contra! h
  have hlarge := pow_le_pow_left₀ hp0.le h 3
  have hsq : 26^3 < p^2 := by nlinarith only [hp, sq_nonneg (p-233)]
  have hprod := mul_pos hp0 (sub_pos.mpr hsq)
  nlinarith only [hcube, hlarge, hprod]

/-- The size cutoff forces the last digit even when the digit word alone
is prescribed. This conclusion needs no parity hypothesis on a or v. -/
theorem force_center (a v t m : ℤ) (ha : 2 ≤ a) (hv : 1 ≤ v) (ht : 0 ≤ t)
    (hrow : 2*t*D a (a*v-1)+C a (a*v-1) = P a (a*v-1)*m)
    (hsize : (t*P a (a*v-1)+D a (a*v-1))^3 ≤ 13^3*(P a (a*v-1))^4) :
    2*t = center a v := by
  have hg := gram_bounds a (a*v-1) ha (base_pos a v ha hv)
  have hc := center_bounds a v ha hv
  have ht' := twice_floor_lt _ _ _ hg.1 hg.2.1 ht hsize
  have he := Int.modEq_iff_dvd.mpr (center_congruence a v t m hrow)
  change center a v % P a (a*v-1) = (2*t) % P a (a*v-1) at he
  rw [Int.emod_eq_of_lt hc.1.le hc.2, Int.emod_eq_of_lt (by omega) ht'] at he
  exact he.symm

/-- An integral half of the prescribed center exists only at even parameters. -/
theorem center_parity (a v t : ℤ) (ht : 2*t = center a v) : 2 ∣ a ∧ 2 ∣ v := by
  have hmod : ∀ x y : ZMod 2, center x y = 0 ↔ x = 0 ∧ y = 0 := by decide
  have h := congrArg (Int.castRingHom (ZMod 2)) ht
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hzero : center (a : ZMod 2) (v : ZMod 2) = 0 := by simpa [center, htwo] using h.symm
  obtain ⟨ha, hv⟩ := (hmod _ _).mp hzero
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hv⟩

theorem benchmark_trace (a v t m : ℤ) (ha : 2 ≤ a) (hv : 1 ≤ v) (ht : 0 ≤ t)
    (hrow : 2*t*D a (a*v-1)+C a (a*v-1) = P a (a*v-1)*m)
    (hsize : (t*P a (a*v-1)+D a (a*v-1))^3 ≤ 13^3*(P a (a*v-1))^4) :
    2*(t*P a (a*v-1)+D a (a*v-1)) = traceValue a (-v) := by
  rw [← signed_trace, ← force_center a v t m ha hv ht hrow hsize]
  ring

/-- Every row constructed with an integral center passes the relative cutoff,
uniformly in both positive even parameters. -/
theorem size_control (a v t : ℤ) (ha : 2 ≤ a) (hv : 2 ≤ v) (ht : 2*t = center a v) :
    a^5*(t*P a (a*v-1)+D a (a*v-1))^3 < 2*(P a (a*v-1))^4 := by
  let f := a*v-1
  let p := P a f
  let d := D a f
  have hf := base_pos a v ha (by omega)
  have hg := gram_bounds a f ha hf
  have hpos := (center_bounds a v ha (by omega)).1
  have hp : 0 < p := by have := hg.1; dsimp [p]; omega
  have ha0 : 0 < a := by omega
  have ht0 : 0 ≤ t := by omega
  have htf : 2*(t+1) ≤ a*f^4 := by change 2*t = a*f^4-v at ht; omega
  have hcube := pow_le_pow_left₀ (by omega : 0 ≤ 2*(t+1)) htf 3
  have hscale : a^5*(t+1)^3 ≤ 2*p := by
    have h := mul_le_mul_of_nonneg_left hcube (pow_nonneg ha0.le 5)
    have hden : a^8*f^12 ≤ 16*p := hg.2.2.2.2
    nlinarith only [h, hden]
  have hu : t*p+d < (t+1)*p := by
    have h : d < p := hg.2.2.1
    linarith
  have hu0 : 0 ≤ t*p+d := add_nonneg (mul_nonneg ht0 hp.le) hg.2.1
  have hu3 := pow_lt_pow_left₀ hu hu0 (by decide : 3 ≠ 0)
  change a^5*(t*p+d)^3 < 2*p^4
  calc
    _ < a^5*((t+1)*p)^3 := mul_lt_mul_of_pos_left hu3 (pow_pos ha0 5)
    _ = (a^5*(t+1)^3)*p^3 := by ring
    _ ≤ (2*p)*p^3 := mul_le_mul_of_nonneg_right hscale (pow_nonneg hp.le 3)
    _ = _ := by ring

end Bounds

end PellThirteenWords

#print axioms PellThirteenWords.sign_identity
#print axioms PellThirteenWords.benchmark_trace
#print axioms PellThirteenWords.size_control
