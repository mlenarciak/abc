import AsymKernel

/-! Height cutoffs for the Mordell sequence, including the exact benchmark. -/
namespace ABCHeight.Asym

open TwoNorms.Benchmark

private theorem x_large {b : ℕ} (h : tower 38 ≤ 6*b) : 172 ≤ 29^b := by
  have hb : 2 ≤ b := by
    have := (tower_large (by decide : 1 ≤ 38)).trans h
    omega
  exact (by decide : 172 ≤ 29^2).trans (Nat.pow_le_pow_right (by decide) hb)

set_option exponentiation.threshold 512 in
theorem benchmark {b h : ℕ} (hh : Hits b h) : 6*b < tower 38 := by
  by_contra! hb
  have hp := F_pos b
  have hd : h ≠ 0 := by
    intro he
    have := hh.1
    simp [he] at this
    omega
  have hx := x_large hb
  have ht := Nat.mul_le_mul_right ((29^b)^2) hx
  rw [← pow_succ',show 2+1 = (3:ℕ) by decide] at ht
  have hv : h^4 < F b := by
    have hl := divisor_38 hh.1 hb
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hd) (by decide : 4 ≤ 446)) hl
  have := hh.2.trans_lt (hv.trans_le (upper_F b))
  omega

theorem kernel_threshold {b D Y : ℕ} (he : F b = D*Y^2) (hb : tower 38 ≤ 6*b) :
    170^2*29^b < D^2 := by
  have hx := x_large hb
  have hF := F_pos b
  have hD : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
    omega
  have big : 170^2*29^b < F b := by
    have h := Nat.mul_le_mul_right (29^b) hx
    rw [← sq] at h
    unfold F
    omega
  apply big.trans
  by_contra! h
  have h₁ := Nat.pow_le_pow_right hD (by decide : 223 ≤ 224)
  have h₂ := Nat.pow_le_pow_left h 112
  rw [← pow_mul] at h₂
  rw [show (2*112:ℕ)=224 by decide] at h₂
  have h₃ := Nat.pow_le_pow_right hF (by decide : 112 ≤ 222)
  exact (kernel_38 he hb).not_ge (h₁.trans (h₂.trans h₃))

#print axioms benchmark
#print axioms kernel_threshold
#print axioms divisor_38
#print axioms kernel_38
#print axioms square_tower
#print axioms defect
#print axioms smooth_defect

end ABCHeight.Asym
