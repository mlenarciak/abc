import WittTopMain

/-! # The minimum opposite weight at every feasible first weight -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Spine
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m r b U : ℕ}

theorem threshold_exists (hh : 0 < h) : ∃ U, Threshold p h U := by
  have hp := (Fact.out : p.Prime)
  have he : p^h ≤ lowerCapacity p h (p*p^(h-1)) := by
    rw [← pow_succ',Nat.sub_add_cancel hh]
    have hw := single_le_sum (s := range h)
      (f := fun i => p^i*(p^h/p^i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hh)
    simpa only [lowerCapacity,pow_zero,Nat.div_one,one_mul] using hw
  have H : ∃ t, p^h ≤ lowerCapacity p h (p*t) := ⟨_,he⟩
  let t := Nat.find H
  have ht : p^h ≤ lowerCapacity p h (p*t) := Nat.find_spec H
  have hu : t ≤ p^(h-1) := Nat.find_min' H he
  have ht' : 0 < t := by
    by_contra! hbad
    rw [Nat.eq_zero_of_le_zero hbad] at ht
    exact (not_le_of_gt (pow_pos hp.pos h)) (by simpa [lowerCapacity] using ht)
  refine ⟨t-1,by omega,?_,by rw [Nat.sub_add_cancel ht']; exact ht⟩
  by_contra! hu'
  have : t ≤ t-1 := Nat.find_min' H hu'
  omega

def minimumOpposite (p h b r n U : ℕ) :=
  let N := (n-r)/p
  let L := p^(h-1)*b
  r+p*max L ((h+2)*L + greedy p (h-1) N U - N)

theorem minimum_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hn : r+p^h*b ≤ n) (H : Threshold p h U) :
    RegionPoint k p h b r n m ↔ minimumOpposite p h b r n U ≤ m := by
  have hp := (Fact.out : p.Prime)
  rw [frontier_iff hh hb hr H,and_iff_right hn]
  let L := p^(h-1)*b
  let N := (n-r)/p
  let D := (h+2)*L + greedy p (h-1) N U
  have hl : p*L = p^h*b := by
    unfold L
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
  change r+p^h*b ≤ m ∧ D ≤ N+(m-r)/p ↔ r+p*max L (D-N) ≤ m
  rw [← hl]
  constructor
  · rintro ⟨hm,hD⟩
    have hu : D-N ≤ (m-r)/p := Nat.sub_le_iff_le_add'.mpr hD
    rw [Nat.le_div_iff_mul_le hp.pos,mul_comm] at hu
    rcases max_choice L (D-N) with he|he <;> rw [he] <;> omega
  · intro hm
    have hn' := Nat.mul_le_mul_left p (le_max_left L (D-N))
    have hu := Nat.mul_le_mul_left p (le_max_right L (D-N))
    have hd : D-N ≤ (m-r)/p := by
      rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
      omega
    omega

end ABCHeight.WittArc
