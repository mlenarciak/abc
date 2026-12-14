import WittSpineMain
import WittLucasDigits

/-! # The common scale of the necessary and sufficient digit bounds -/

namespace ABCHeight.WittArc

open Spine
variable {k : Type*} [Field k] {p b h r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

def ScaledBudget (p h b N M : ℕ) : Prop :=
  ∀ j < p^(h-1), ¬ p ∣ N.choose j → lowerCapacity p h (p*j) < p^h →
    (h+2)*(p^(h-1)*b)+j ≤ N+M

lemma scaled_possible (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hn : r+p^h*b ≤ n) (hm : r+p^h*b ≤ m)
    (H : ScaledBudget p h b ((n-r)/p) ((m-r)/p)) :
    RegionPoint k p h b r n m := by
  have hp := (Fact.out : p.Prime)
  apply digit_possible hh hb hr hn hm
  intro j hj hw hf
  have hd : (¬ p ∣ ((n-r)%p).choose (j%p)) ∧ ¬ p ∣ ((n-r)/p).choose (j/p) := by
    simpa only [digits (p := p) (n := n-r) (j := j) 1,pow_one] using hw
  have hres := (binomial_below_prime (Nat.mod_lt _ hp.pos)).mp hd.1
  have hu : j/p < p^(h-1) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,← pow_succ,Nat.sub_add_cancel hh]
    exact hj
  have hF := (lowerCapacity_mono p h (Nat.mul_div_le j p)).trans_lt hf
  have hx := Nat.mul_le_mul_left p (H _ hu hd.2 hF)
  rw [mul_add,mul_left_comm p (h+2),← mul_assoc p,← pow_succ',
    Nat.sub_add_cancel hh,mul_add p] at hx
  have hwj := Nat.mod_add_div j p
  have hwn := Nat.mod_add_div (n-r) p
  have hwm := Nat.mul_div_le (m-r) p
  omega

lemma RegionPoint.lucas_data (H : RegionPoint k p h b r n m)
    (hh : 0 < h) :
    LucasBounds p h b ((n-r)/p) ((m-r)/p) := by
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb,hr⟩ := H
  have B := lucas_upper hh (fun _ h => (hQ _ h).1)
    (fun _ h => (hQ _ h).2) hm he hz
  rwa [hb,hr] at B

end ABCHeight.WittArc
