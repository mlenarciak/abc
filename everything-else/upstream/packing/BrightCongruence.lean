import BrightBudget

/-!
# Congruent prime powers give primitive triples

All sums and products use explicit finite prime sets. The signed
vector is written multiplicatively as the ratio of its positive and
negative parts. No extra coprimality or noncollision input is needed.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

open UniqueFactorizationMonoid (radical_mul_dvd radical_pow_dvd
  radical_prod_dvd radical_dvd_self)

def PrimeSet (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

def part (s : Finset ℕ) (z : ℕ → ℤ) : ℕ :=
  ∏ p ∈ s, p ^ (z p).toNat

def mass (s : Finset ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ p ∈ s, |(z p : ℝ)| * log p

def signed (s : Finset ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ p ∈ s, (z p : ℝ) * log p

def theta (s : Finset ℕ) : ℝ := ∑ p ∈ s, log p

def modulus (s : Finset ℕ) : ℕ :=
  ⌈(theta s + 2 * (s.card : ℝ)) / log 2⌉₊

lemma modulus_lower (s : Finset ℕ) :
    theta s + 2 * (s.card : ℝ) ≤ (modulus s : ℝ) * log 2 :=
  (div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)).mp (Nat.le_ceil _)

lemma modulus_upper (s : Finset ℕ) :
    ((modulus s : ℝ) - 1) * log 2 < theta s + 2 * (s.card : ℝ) := by
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  have ht : 0 ≤ theta s := Finset.sum_nonneg fun p _ => log_natCast_nonneg p
  apply (lt_div_iff₀ hp).mp
  unfold modulus
  linarith [Nat.ceil_lt_add_one
    (show 0 ≤ (theta s + 2 * (s.card : ℝ)) / log 2 by positivity)]

lemma part_pos {s : Finset ℕ} (hs : PrimeSet s) (z : ℕ → ℤ) :
    0 < part s z :=
  Finset.prod_pos fun p hp => pow_pos (hs p hp).pos _

lemma coprime_parts {s : Finset ℕ} (hs : PrimeSet s) (z : ℕ → ℤ) :
    Nat.Coprime (part s z) (part s (-z)) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  by_cases he : p = q
  · subst q
    rcases le_total (z p) 0 with hz | hz
    · simp [Int.toNat_of_nonpos hz]
    · simp [Int.toNat_of_nonpos (neg_nonpos.mpr hz)]
  exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr he).pow_left _).pow_right _

lemma parts_radical (s : Finset ℕ) (z : ℕ → ℤ) :
    radical (part s z * part s (-z)) ∣ ∏ p ∈ s, p := by
  unfold part
  rw [← Finset.prod_mul_distrib]
  apply radical_prod_dvd.trans
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_add]
  exact radical_pow_dvd.trans radical_dvd_self

lemma log_part {s : Finset ℕ} (hs : PrimeSet s) (z : ℕ → ℤ) :
    log (part s z) = ∑ p ∈ s, ((z p).toNat : ℝ) * log p := by
  unfold part
  push_cast
  rw [Real.log_prod]
  · simp [Real.log_pow]
  intro p hp
  exact pow_ne_zero _ (by exact_mod_cast (hs p hp).ne_zero)

lemma log_parts_sum {s : Finset ℕ} (hs : PrimeSet s) (z : ℕ → ℤ) :
    log (part s z) + log (part s (-z)) = mass s z := by
  rw [log_part hs, log_part hs, ← Finset.sum_add_distrib]
  unfold mass
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← add_mul, Pi.neg_apply]
  congr 1
  rw [← Nat.cast_add, Int.toNat_add_toNat_neg_eq_natAbs, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast]

lemma log_parts_diff {s : Finset ℕ} (hs : PrimeSet s) (z : ℕ → ℤ) :
    log (part s z) - log (part s (-z)) = signed s z := by
  rw [log_part hs, log_part hs, ← Finset.sum_sub_distrib]
  unfold signed
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← sub_mul, Pi.neg_apply]
  congr 1
  exact_mod_cast Int.toNat_sub_toNat_neg (z p)

lemma parts_ne {s : Finset ℕ} (hs : PrimeSet s) {z : ℕ → ℤ}
    (hz : ∃ p ∈ s, z p ≠ 0) : part s z ≠ part s (-z) := by
  obtain ⟨p, hp, hn⟩ := hz
  have hm : 0 < mass s z := by
    refine Finset.sum_pos' (fun q _ => mul_nonneg (abs_nonneg _) (log_natCast_nonneg q))
      ⟨p, hp, ?_⟩
    exact mul_pos (abs_pos.mpr (by exact_mod_cast hn))
      (log_pos (by exact_mod_cast (hs p hp).one_lt))
  intro he
  have hc := coprime_parts hs z
  rw [he, Nat.coprime_self] at hc
  rw [← log_parts_sum hs, he, hc] at hm
  simp at hm

lemma triangle (s : Finset ℕ) (z : ℕ → ℤ) :
    |signed s z| ≤ mass s z := by
  unfold signed mass
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro p _
  rw [abs_mul, abs_of_nonneg (log_natCast_nonneg p)]

lemma radical_bound {a b c k P : ℕ} (ha : 0 < a)
    (hac : a ≤ c) (hk : 2 ^ k ∣ a) (hP : radical (b * c) ∣ P) (hP0 : 0 < P) :
    radical (a * b * c) * 2 ^ k ≤ 2 * c * P := by
  have hr : radical a * 2 ^ k ≤ 2 * a := by
    obtain ⟨d, hd⟩ := hk
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [hd, h, mul_zero] at ha; omega)
    rw [hd]
    have hrd : radical (2 ^ k * d) ∣ 2 * d :=
      radical_mul_dvd.trans
        (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self) radical_dvd_self)
    calc
      _ ≤ 2 * d * 2 ^ k := Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) hrd)
      _ = _ := by ring
  rw [mul_assoc a b c]
  calc
    _ ≤ (radical a * P) * 2 ^ k :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) hP0)
        (radical_mul_dvd.trans (mul_dvd_mul_left _ hP)))
    _ = radical a * 2 ^ k * P := by ring
    _ ≤ 2 * c * P := Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul_left _ hac))

lemma extract_ordered {s : Finset ℕ} (hs : PrimeSet s)
    {b c : ℕ} (hb : 0 < b) (hbc : b < c) (hcop : Nat.Coprime b c)
    (hcong : b ≡ c [MOD 2 ^ modulus s])
    (hsupp : radical (b * c) ∣ ∏ p ∈ s, p) :
    ∃ t : Triple, 2 * t.H = log b + log c + |log b - log c| ∧
        2 * (s.card : ℝ) - log 2 ≤ t.E := by
  let a := c - b
  have ha : 0 < a := Nat.sub_pos_of_lt hbc
  have hc : 0 < c := hb.trans hbc
  have hprim : Nat.Coprime a b := (Nat.coprime_sub_self_left hbc.le).mpr hcop.symm
  let t : Triple := ⟨a, b, c, ha, hb, Nat.sub_add_cancel hbc.le, hprim⟩
  refine ⟨t, ?_, ?_⟩
  · have hl : log b < log c := log_lt_log (by positivity) (by exact_mod_cast hbc)
    rw [abs_of_neg (sub_neg.mpr hl)]
    change 2 * log c = _
    ring
  have hp : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p h => (hs p h).pos
  have hh := radical_bound ha (Nat.sub_le c b)
    ((Nat.modEq_iff_dvd' hbc.le).mp hcong) hsupp hp
  have hr := Nat.radical_pos (a * b * c)
  have he := log_le_log (by positivity : 0 < ((radical (a * b * c) * 2 ^ modulus s : ℕ) : ℝ))
    (show ((radical (a * b * c) * 2 ^ modulus s : ℕ) : ℝ) ≤
      ((2 * c * ∏ p ∈ s, p : ℕ) : ℝ) by exact_mod_cast hh)
  have ht : log ((∏ p ∈ s, p : ℕ) : ℝ) = theta s := by
    rw [Nat.cast_prod]
    exact Real.log_prod fun p h => by exact_mod_cast (hs p h).ne_zero
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), ht,
    Nat.cast_mul, log_mul (by positivity) (by positivity),
    Nat.cast_pow, Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  change 2 * (s.card : ℝ) - log 2 ≤ log c - log ((radical (a * b * c) : ℕ) : ℝ)
  linarith [modulus_lower s]

/-- Exact conversion of a nonzero signed vector in the congruence kernel. -/
theorem extract {s : Finset ℕ} (hs : PrimeSet s) {z : ℕ → ℤ}
    (hz : ∃ p ∈ s, z p ≠ 0)
    (hcong : part s z ≡ part s (-z) [MOD 2 ^ modulus s]) :
    ∃ t : Triple, 2 * t.H = mass s z + |signed s z| ∧
        2 * (s.card : ℝ) - log 2 ≤ t.E := by
  rw [← log_parts_sum hs, ← log_parts_diff hs]
  rcases lt_or_gt_of_ne (parts_ne hs hz) with h | h
  · exact extract_ordered hs (part_pos hs _) h (coprime_parts hs z) hcong (parts_radical s z)
  · rw [add_comm (log (part s z)) (log (part s (-z))), abs_sub_comm]
    exact extract_ordered hs (part_pos hs _) h (coprime_parts hs z).symm hcong.symm
      (by rw [mul_comm]; exact parts_radical s z)

/-- The extra generator makes the lattice full-dimensional.
The separate integer coefficient is allowed at this interface. -/
def length (s : Finset ℕ) (z : ℕ → ℤ) (k : ℤ) : ℝ :=
  mass s z + |signed s z + (k : ℝ) * (s.card : ℝ) ^ 3|

def Short (s : Finset ℕ) (B : ℝ) : Prop :=
  ∃ (z : ℕ → ℤ) (k : ℤ), ((∃ p ∈ s, z p ≠ 0) ∨ k ≠ 0) ∧
    part s z ≡ part s (-z) [MOD 2 ^ modulus s] ∧ length s z k ≤ B

lemma aux_zero {s : Finset ℕ} {z : ℕ → ℤ} {k : ℤ}
    (h : length s z k < (s.card : ℝ) ^ 3) : k = 0 := by
  by_contra hk
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k| by have h' := abs_pos.mpr hk; omega)
  have hc : (s.card : ℝ) ^ 3 ≤ |(k : ℝ) * (s.card : ℝ) ^ 3| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.card : ℝ) ^ 3)]
    exact le_mul_of_one_le_left (by positivity) hk'
  apply h.not_ge
  refine hc.trans ?_
  unfold length
  calc
    _ = |(-signed s z) + (signed s z + (k : ℝ) * (s.card : ℝ) ^ 3)| := by rw [neg_add_cancel_left]
    _ ≤ |-signed s z| + |signed s z + (k : ℝ) * (s.card : ℝ) ^ 3| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; exact add_le_add_left (triangle s z) _

/-- The exact window from the packing paper, with no error term
beyond the integer rounding at the modulus. -/
theorem Short.window {s : Finset ℕ} {B q : ℝ} (h : Short s B) (hs : PrimeSet s)
    (hq : 0 < q) (hb : B < (s.card : ℝ) ^ 3)
    (hc : q * B ≤ 2 * ((s.card : ℝ) ^ 2 * log s.card ^ 2)) :
    ∃ t : Triple, Window q s.card t := by
  obtain ⟨z, k, hk, hmod, hlen⟩ := h
  have hk' := aux_zero (hlen.trans_lt hb)
  subst k
  obtain ⟨t, ht, he⟩ := extract hs (hk.resolve_right (by simp)) hmod
  refine ⟨t, ?_, he⟩
  simp only [length, Int.cast_zero, zero_mul, add_zero, ← ht] at hlen
  linarith [mul_le_mul_of_nonneg_left hlen hq.le]

end BrightABC
