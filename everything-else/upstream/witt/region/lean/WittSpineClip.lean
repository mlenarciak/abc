import WittSpineScaled

/-! # Clipping a single digit commutes with every relevant downward shift -/

namespace ABCHeight.WittArc.Spine

variable {p b h N M c d j : ℕ} [Fact p.Prime]

def clip (p d c N : ℕ) : ℕ :=
  N%p^d + p^d * min (c-1) (N/p^d%p)

lemma mod_digit (p d N : ℕ) :
    N%p^(d+1) = N%p^d + p^d * (N/p^d%p) := by
  rw [← Nat.mod_add_div (N%p^(d+1)) (p^d),pow_succ,
    Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]

lemma clip_lt (hc : 0 < c) : clip p d c N < p^d*c := by
  have hp := (Fact.out : p.Prime)
  have he := Nat.mod_lt N (pow_pos hp.pos d)
  have hf := Nat.mul_le_mul_left (p^d) (show min (c-1) (N/p^d%p)+1 ≤ c by omega)
  rw [Nat.mul_succ] at hf
  unfold clip
  omega

lemma digit_bound (hj : j < p^d*c) (hc : c ≤ p) (hd : ¬ p ∣ N.choose j) :
    j ≤ clip p d c N := by
  have hp := (Fact.out : p.Prime)
  have hv : j/p^d < c := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos d)).mpr
    (by rwa [mul_comm])
  obtain ⟨hl,hu⟩ := (digits d).mp hd
  have hlow : j%p^d ≤ N%p^d := by
    by_contra! h
    exact hl (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)
  have hhigh : j/p^d ≤ N/p^d%p := by
    apply (binomial_below_prime (Nat.mod_lt _ hp.pos)).mp
    have H := (small_digits (d := 1) (p := p) (n := N/p^d)
      (show j/p^d < p^1 by rw [pow_one]; omega)).mp hu
    rwa [pow_one] at H
  have H := Nat.mul_le_mul_left (p^d) (show j/p^d ≤ min (c-1) (N/p^d%p) by omega)
  have H' := Nat.mod_add_div j (p^d)
  unfold clip
  omega

lemma shift_nonzero {q a : ℕ} (hj : j + p^d*q < p^(d+1)) (he : a = j+p^d*q) :
    ¬ p ∣ a.choose j := by
  have hp := (Fact.out : p.Prime)
  have hu : a / p^d < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
    rwa [he,← pow_succ']
  rw [digits d,binomial_below_prime hu]
  refine ⟨?_,Nat.div_le_div_right (by omega)⟩
  rw [he,Nat.add_mul_mod_self_left,Nat.choose_self]
  exact hp.not_dvd_one

lemma shift_clip {x A e : ℕ} (hd : d+1 ≤ h-1)
    (he : N = p^(h-1)*e+(x+A)) (hx : x ≤ clip p d c N) :
    ¬ p ∣ A.choose (clip p d c N - x) := by
  have hp := (Fact.out : p.Prime)
  let q := N/p^d%p - min (c-1) (N/p^d%p)
  have hc : N % p^(d+1) = clip p d c N + p^d*q := by
    rw [mod_digit,clip,add_assoc,← mul_add]
    unfold q
    rw [Nat.add_sub_of_le (min_le_right _ _)]
  have hu := Nat.mod_lt N (pow_pos hp.pos (d+1))
  have hl : clip p d c N-x+p^d*q < p^(d+1) := by omega
  have hnd : ¬ p ∣ (p^(h-1)*e+A).choose (clip p d c N-x) := by
    rw [small_digits (show clip p d c N-x < p^(d+1) by omega)]
    apply shift_nonzero hl
    have hmod := Nat.mod_add_div N (p^(d+1))
    have ht : p^(h-1)*e+A =
        (clip p d c N-x+p^d*q) + p^(d+1)*(N/p^(d+1)) := by omega
    rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  rw [small_digits (show clip p d c N-x < p^(d+1) by omega)] at hnd ⊢
  obtain ⟨w,hw⟩ := pow_dvd_pow p hd
  rw [hw,mul_assoc,add_comm,Nat.add_mul_mod_self_left] at hnd
  exact hnd

end ABCHeight.WittArc.Spine
