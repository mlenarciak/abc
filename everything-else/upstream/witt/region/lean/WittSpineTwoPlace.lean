import WittSpineSharp

/-! # Testing the top two digits of the guard -/

namespace ABCHeight.WittArc

open Spine
variable {p b d h c u v : ℕ} [Fact p.Prime]

lemma Spine.cap_two (hu : u < p) :
    lowerCapacity p (d+3) (p*(p^(d+1)*c+p^d*u)) =
      ((d+3)*c*p+(d+2)*u)*p^(d+1) := by
  have hp := (Fact.out : p.Prime)
  have he : p^(d+1)*u < p^(d+2) := by
    conv => rhs; rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hu (pow_pos hp.pos _)
  have hc : lowerCapacity p (d+2) (p^(d+1)*u) = (d+2)*(p^(d+1)*u) := by
    rw [capacity_decomp,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    simp [lowerCapacity]
  rw [mul_add,← mul_assoc p,← pow_succ',← mul_assoc p,← pow_succ',
    Nat.add_comm (p^(d+2)*c),capacity_decomp,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt he, Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
    Nat.div_eq_of_lt he,zero_add,hc]
  rw [show p^(d+2) = p*p^(d+1) from pow_succ' _ _]
  ring

theorem two_place_failure (hh : 3 ≤ h) (hc : 0 < c) (hc' : c < p)
    (hu : u < p) (hv : v ≤ u) (hx : 2*u < p+v)
    (hl : h*c*p+(h-1)*v < p*p) (hr : p*p+u ≤ h*c*p+(h-1)*u) :
    ¬ WindowGuard p h := by
  intro W
  have hp := (Fact.out : p.Prime)
  obtain ⟨d,rfl⟩ : ∃ d, h = d+3 := ⟨h-3,by omega⟩
  have hpos := pow_pos hp.pos d
  have hpos' := pow_pos hp.pos (d+1)
  have hna : ¬ p^(d+1+1) ∣ p^(d+1)*c := by
    rw [pow_succ, Nat.mul_dvd_mul_iff_left hpos']
    exact Nat.not_dvd_of_pos_of_lt hc hc'
  have ha : p^(d+1)*c < p^(d+3-1) := by
    rw [show d+3-1=d+1+1 by omega,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hc' hpos'
  have hu' : p^d*u < p^(d+1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hu hpos
  have hv' : ¬ p ∣ (p^d*u).choose (p^d*v) := by
    rw [digits d,Nat.mul_mod_right,Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos,Nat.choose_self,
      binomial_below_prime hu]
    exact ⟨hp.not_dvd_one,hv⟩
  have hx' : 2*(p^d*u) < p^(d+1)+p^d*v := by
    rw [mul_left_comm,pow_succ,← mul_add]
    exact Nat.mul_lt_mul_of_pos_left hx hpos
  have he : p^(d+3) = p*p*p^(d+1) := by
    rw [← sq,← pow_add,show 2+(d+1)=d+3 by omega]
  rw [show d+3-1=d+2 by omega] at hl hr
  have hl' : lowerCapacity p (d+3) (p*(p^(d+1)*c+p^d*v)) < p^(d+3) := by
    rw [cap_two (hv.trans_lt hu),he]
    exact Nat.mul_lt_mul_of_pos_right hl hpos'
  have hw := W (d+1) (by omega) _ ha (dvd_mul_right _ _) hna _ hu' _ hv' hx' hl'
  rw [cap_two hu,he,← mul_assoc p (p^d),← pow_succ',mul_comm (p^(d+1)) u,← add_mul] at hw
  exact hw.not_ge (Nat.mul_le_mul_right _ hr)

end ABCHeight.WittArc
