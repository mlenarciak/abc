import WittSpineLucas

/-! # The next digit of a truncated capacity maximizer -/

namespace ABCHeight.WittArc.Spine

open Finset
variable {p d t q v L c j : ℕ} [Fact p.Prime]

def Pays (p d t q v : ℕ) : Prop :=
  ∀ j, ¬ p ∣ q.choose j → lowerCapacity p (d+1) j < t*p^d → t*p^d+j ≤ q+v

omit [Fact p.Prime] in
lemma cap_skip (hj : j < p^d) :
    lowerCapacity p (d+1) j = lowerCapacity p d j := by
  rw [lowerCapacity,sum_range_succ,Nat.div_eq_of_lt hj,mul_zero,add_zero]
  rfl

omit [Fact p.Prime] in
lemma cap_bound (p d j : ℕ) :
    lowerCapacity p d j ≤ d * j := by
  apply le_trans (b := ∑ _u ∈ range d, j)
  · exact sum_le_sum fun u _ => Nat.mul_div_le j (p^u)
  · rw [sum_const,card_range,smul_eq_mul]

lemma split_large (ht : 0 < t)
    (hbig : t*p^(d+1) ≤ lowerCapacity p (d+2) (q%p^(d+1))) :
    ∃ c L, 0 < L ∧ L ≤ d+1 ∧ c ≤ q/p^d%p ∧ t*p = (d+1)*c+L := by
  have hp := (Fact.out : p.Prime)
  have hq := Nat.mod_lt q (pow_pos hp.pos (d+1))
  rw [cap_skip hq] at hbig
  let c := (t*p-1)/(d+1)
  have htp : 0 < t*p := Nat.mul_pos ht hp.pos
  have hden : 0 < d+1 := Nat.succ_pos d
  have hc : (d+1)*c ≤ t*p-1 := Nat.mul_div_le _ _
  have hrem : t*p-1 < (d+1)*c + (d+1) := by
    have hu := Nat.mod_add_div (t*p-1) (d+1)
    have hv := Nat.mod_lt (t*p-1) hden
    unfold c
    omega
  refine ⟨c,t*p-(d+1)*c,by omega,by omega,?_,by omega⟩
  have h1 := hbig.trans (cap_bound ..)
  rw [pow_succ',← mul_assoc] at h1
  have h2 := Nat.mul_le_mul_right (p^d) (show (d+1)*c ≤ t*p by omega)
  rw [mul_assoc] at h2
  have h3 := Nat.le_of_mul_le_mul_left (h2.trans h1) hden
  rw [mul_comm p] at h3
  rw [← Nat.mod_mul_right_div_self]
  exact (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr h3

lemma cap_step (hc : c < p) (hj : j < p^d) :
    lowerCapacity p (d+2) (c*p^d+j) =
      (d+1)*c*p^d + lowerCapacity p (d+1) j := by
  have hp := (Fact.out : p.Prime)
  have he : c*p^d+j < p^(d+1) := by
    have hh := Nat.mul_le_mul_right (p^d) hc
    rw [Nat.succ_mul] at hh
    rw [pow_succ']
    omega
  rw [cap_skip he, cap_skip hj, capacity_decomp, Nat.add_comm (c*p^d),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_mul_div_right _ _ (pow_pos hp.pos _),
    Nat.div_eq_of_lt hj,zero_add]
  ring

lemma cap_restrict (hL : L ≤ d+1)
    (hj : lowerCapacity p (d+1) j < L*p^d) :
    j < p^d := by
  by_contra! h
  have hv := lowerCapacity_mono p (d+1) h
  rw [capacity_pow (Nat.lt_succ_self _)] at hv
  exact hj.not_ge ((Nat.mul_le_mul_right _ hL).trans hv)

end ABCHeight.WittArc.Spine
