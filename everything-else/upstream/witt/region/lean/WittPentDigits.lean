import WittPentBox

/-! # The two numerical thresholds in the interpolation -/

namespace ABCHeight.WittArc.Pent

def cDigit (p : ℕ) := (p-1)/3
def dDigit (p : ℕ) := (p^2-1-3*p*cDigit p)/2
def fine (p v : ℕ) := v-dDigit p
def cut (p u : ℕ) := u-cDigit p
def gain (p u v : ℕ) := p*cut p u+fine p v

variable {p u v j : ℕ}

lemma cDigit_lt (hp : 0 < p) : 3*cDigit p < p := by unfold cDigit; omega

lemma digit_cost (hj : j < cut p u) : p ≤ 3*(u-j) := by
  unfold cut cDigit at hj
  omega

lemma fine_le (p v : ℕ) : fine p v ≤ v := Nat.sub_le ..

lemma gain_le (hu : u < p) (hv : v < p) : gain p u v < p^2 := by
  have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hu)
  rw [Nat.mul_succ,← sq] at hh
  have ht := Nat.mul_le_mul_left p (Nat.sub_le u (cDigit p))
  unfold gain cut
  have := fine_le p v
  omega

lemma gain_parts (hu : cDigit p ≤ u) :
    p*u+v = gain p u v + (p*cDigit p+min v (dDigit p)) := by
  unfold gain cut fine
  have := congrArg (p * ·) (Nat.sub_add_cancel hu)
  rw [mul_add] at this
  omega

variable [Fact p.Prime]

lemma fine_shape (hv : v < p) (hw : 0 < fine p v) :
    p = 3*cDigit p+1 ∧ p = 2*dDigit p+1 := by
  have hp := (Fact.out : p.Prime)
  have hc := cDigit_lt hp.pos
  have he : p = 3*cDigit p+1 := by
    by_contra hn
    have hh := Nat.mul_le_mul_left p (by omega : 3*cDigit p+2 ≤ p)
    rw [mul_add,← mul_assoc p 3,mul_comm p 3,← sq,mul_two] at hh
    unfold fine dDigit at hw
    omega
  have hm := congrArg (p * ·) he
  rw [mul_add,← mul_assoc p 3,mul_comm p 3,← sq,mul_one] at hm
  refine ⟨he,?_⟩
  rcases hp.eq_two_or_odd with ht|ha
  · omega
  · unfold dDigit
    omega

end ABCHeight.WittArc.Pent
