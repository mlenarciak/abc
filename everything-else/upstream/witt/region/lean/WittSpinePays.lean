import WittSpineCapacity

/-! # The Lucas-digit condition survives subtracting paired inherited charges -/

namespace ABCHeight.WittArc.Spine

variable {p d t q v L c j : ℕ} [Fact p.Prime]

lemma Pays.promote (h : Pays p (d+1) t q v) (hc : c ≤ q/p^d%p)
    (ht : t*p = (d+1)*c+L) (hj : j < p^d) (hd : ¬ p ∣ q.choose j)
    (hf : lowerCapacity p (d+1) j < L*p^d) :
    (d+2)*c*p^d+L*p^d+j ≤ q+v := by
  have hp := (Fact.out : p.Prime)
  have hc' := hc.trans_lt (Nat.mod_lt _ hp.pos)
  have hb : ¬ p ∣ q.choose (c*p^d+j) := by
    refine lift_digits (i := 0) (by simp) hc hj ?_
    simpa using hd
  have hw : t*p^(d+1) = (d+1)*c*p^d+L*p^d := by
    rw [pow_succ',← mul_assoc,ht,add_mul]
  have hu := h _ hb (by rw [hw,cap_step hc' hj]; omega)
  rw [hw] at hu
  rw [show (d+2)*c*p^d = (d+1)*c*p^d+c*p^d by ring]
  omega

lemma Pays.cover (h : Pays p (d+1) t q v) (hc : c ≤ q/p^d%p)
    (ht : t*p = (d+1)*c+L) (hl : 0 < L) :
    (d+2)*c*p^d + L*p^d ≤ q+v := by
  have hp := (Fact.out : p.Prime)
  have hQ := pow_pos hp.pos d
  have hd : ¬ p ∣ q.choose 0 := by
    rw [Nat.choose_zero_right]; exact hp.not_dvd_one
  have hF : lowerCapacity p (d+1) 0 < L*p^d := by
    rw [show lowerCapacity p (d+1) 0 = 0 by simp [lowerCapacity]]
    exact Nat.mul_pos hl hQ
  exact h.promote hc ht hQ hd hF

lemma Pays.descend (h : Pays p (d+1) t q v) (hc : c ≤ q/p^d%p)
    (ht : t*p = (d+1)*c+L) (hL : L ≤ d+1) (i : ℕ) (hmax : i ≤ (d+1)*c)
    (hi : i*p^d ≤ q) :
    Pays p d L (q-i*p^d) (v-((d+2)*c-i)*p^d) := by
  intro j hj hf
  have hs := cap_restrict hL hf
  have he : (q-i*p^d)%p^d = q%p^d := by
    conv => rhs; rw [← Nat.sub_add_cancel hi, Nat.add_mul_mod_self_right]
  rw [small_digits hs,he,← small_digits hs] at hj
  have hu := h.promote hc ht hs hj hf
  have hv : i*p^d ≤ (d+2)*c*p^d := Nat.mul_le_mul_right (p^d) (hmax.trans (Nat.mul_le_mul_right c (Nat.le_succ (d+1))))
  rw [Nat.sub_mul]
  omega

end ABCHeight.WittArc.Spine
