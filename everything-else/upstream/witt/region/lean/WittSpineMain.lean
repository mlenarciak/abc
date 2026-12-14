import WittSpineLift

/-! # A Lucas-digit sufficient condition for all Witt lengths -/

noncomputable section
namespace ABCHeight.WittArc

open Mesh Finset Spine
variable {k : Type*} [Field k] {p b h r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

/-- Every digitwise subindex with capacity below the first full block
must fit in the available excess. -/
def DigitBudget (p h b r n m : ℕ) : Prop :=
  ∀ j < p^h, ¬ p ∣ (n-r).choose j → lowerCapacity p h j < p^h →
    (h+2)*(p^h*b)+2*r+j ≤ n+m

theorem digit_possible (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hn : r+p^h*b ≤ n) (hm : r+p^h*b ≤ m) (H : DigitBudget p h b r n m) :
    RegionPoint k p h b r n m := by
  have hp := (Fact.out : p.Prime)
  have hK := pow_pos hp.pos h
  have hl : b ≤ (n-r)/p^h := by
    rw [Nat.le_div_iff_mul_le hK,mul_comm]
    omega
  have ht : b ≤ (m-r)/p^h := by
    rw [Nat.le_div_iff_mul_le hK,mul_comm]
    omega
  by_cases hw : (h+2)*b ≤ (n-r)/p^h+(m-r)/p^h
  · exact grid_possible hh hb hr ⟨hl,ht,hw⟩
  have he (x : ℕ) (hx : r ≤ x) : r+(x-r)/p^h*p^h+(x-r)%p^h = x := by
    rw [add_assoc,add_comm (_ * _),mul_comm ( (x-r)/p^h ),Nat.mod_add_div]
    omega
  let a := (n-r)/p^h+(m-r)/p^h
  let q := (n-r)%p^h
  let v := (m-r)%p^h
  have hq : q < p^h := Nat.mod_lt _ hK
  have hv : v < p^h := Nat.mod_lt _ hK
  have hsum : n+m = 2*r + a*p^h + q + v := by
    have hu := he n (by omega)
    have hw' := he m (by omega)
    unfold a q v
    rw [add_mul]
    omega
  have hf : n+m < 2*r + (a+2)*p^h := by
    rw [add_mul]
    omega
  have hb' : (h+2)*b < a+2 := by
    have hz := H 0 hK (by rw [Nat.choose_zero_right]; exact hp.not_dvd_one)
      (by simpa [lowerCapacity] using hK)
    rw [mul_comm (p^h),← mul_assoc] at hz
    exact Nat.lt_of_mul_lt_mul_right (show (h+2)*b*p^h < (a+2)*p^h by omega)
  have ha : a+1 = (h+2)*b := by change ¬ (h+2)*b ≤ a at hw; omega
  have hG : Pays p h 1 q v := by
    intro j hj hF
    have hj' := cap_restrict (show 1 ≤ h+1 by omega) hF
    rw [cap_skip hj',one_mul] at hF
    have hJ := H j hj' ((small_digits hj').mpr hj) hF
    rw [mul_comm (p^h),← mul_assoc,← ha,add_mul,one_mul] at hJ
    rw [one_mul]
    omega
  apply residue_piece hh hr (piece_of_pays hh hb hl ht ha hG)
  · rw [← add_assoc]; exact (he n (by omega)).le
  · rw [← add_assoc]; exact (he m (by omega)).le

end ABCHeight.WittArc
