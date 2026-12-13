import SeedDenominator
namespace IsogenyDenominator
def T (r s : ℕ) := r*s*(r^2-s^2)
def N (r s d h : ℕ) := 2*d*h*(r^2+s^2)

theorem cancellation {r s d h : ℕ} (hrs : s<r) (cop : r.Coprime s)
    (ro : Odd r) (so : Odd s) (eq : r^4+s^4=2*d*h^2) :
    (T r s).gcd (N r s d h)=4 ∧ 8 ∣ T r s := by
  have le : s^2≤r^2 := Nat.pow_le_pow_left hrs.le _
  have odd8 {q : ℕ} (o : Odd q) : ∃ i : ZMod 8, (q : ZMod 8)=2*i+1 := by
    obtain ⟨k,hk⟩ := o
    exact ⟨k,by simp [hk]⟩
  have ⟨ht,hn⟩ := SeedDenominator.dyadic r s d h (odd8 ro) (odd8 so) (by simpa using congrArg (fun n : ℕ => (n : ZMod 8)) eq)
  have ht8 : 8 ∣ T r s := (ZMod.natCast_eq_zero_iff ..).mp (by simpa [T,Nat.cast_sub le] using ht)
  have hn4 : N r s d h % 8 = 4 := by
    have e : (N r s d h : ZMod 8)=4 := by simpa [N] using hn
    simpa [ZMod.val_natCast,show (4:ZMod 8).val=4 by decide] using congrArg ZMod.val e
  have h4 : 4 ∣ N r s d h := by omega
  obtain ⟨b,hb⟩ := dvd_trans (by decide : 4 ∣ 8) ht8
  obtain ⟨a,ha⟩ := h4
  have hc : b.Coprime a := by
    apply Nat.coprime_of_dvd
    intro p hp pb pa
    have h2 : p≠2 := by rintro rfl;omega
    letI : Fact p.Prime := ⟨hp⟩
    have pr : (r:ZMod p)≠0 ∨ (s:ZMod p)≠0 := by
      by_contra! contra
      have hh := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp contra.1) ((ZMod.natCast_eq_zero_iff ..).mp contra.2)
      rw [cop.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    have ht0 : (T r s : ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (hb ▸ dvd_mul_of_dvd_right pb _)
    have hn0 : (N r s d h : ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (ha ▸ dvd_mul_of_dvd_right pa _)
    exact SeedDenominator.no_odd_pole (r:ZMod p) s d h
      (by change ((2:ℕ):ZMod p)≠0; rw [ne_eq,ZMod.natCast_eq_zero_iff]; exact fun e => h2 ((Nat.dvd_prime Nat.prime_two).mp e |>.resolve_left hp.ne_one))
      pr (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) eq) (by simpa [T,Nat.cast_sub le] using ht0) (by simpa [N] using hn0)
  exact ⟨by rw [hb,ha,Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one],ht8⟩

theorem denominator {r s d h : ℕ} (hs : 0<s) (hrs : s<r) (cop : r.Coprime s)
    (ro : Odd r) (so : Odd s) (eq : r^4+s^4=2*d*h^2) :
    (((N r s d h : ℚ)/(T r s : ℚ))^2).den=(T r s/4)^2 := by
  have hg := (cancellation hrs cop ro so eq).1
  have ht : T r s ≠ 0 := by
    unfold T
    have := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hrs (by decide : 2≠0))
    exact mul_ne_zero (mul_ne_zero (hs.trans hrs).ne' hs.ne') this.ne'
  rw [Rat.den_pow]
  congr 1
  change (((N r s d h : ℤ):ℚ)/((T r s : ℤ):ℚ)).den=_
  rw [← Rat.divInt_eq_div, Rat.den_divInt]
  simp [ht,Int.gcd,hg]

open UniqueFactorizationMonoid

theorem radical_denominator {r s d h : ℕ} (hs : 0<s) (hrs : s<r) (cop : r.Coprime s)
    (ro : Odd r) (so : Odd s) (eq : r^4+s^4=2*d*h^2) :
    radical (((N r s d h : ℚ)/(T r s : ℚ))^2).den=radical (T r s) := by
  rw [denominator hs hrs cop ro so eq, radical_pow _ (by decide : 2≠0)]
  obtain ⟨k,hk⟩ := (cancellation hrs cop ro so eq).2
  rw [hk, show 8*k/4=2*k by omega]
  have hk0 : k≠0 := by
    intro e
    have hpos : 0<T r s := Nat.mul_pos (Nat.mul_pos (hs.trans hrs) hs)
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hrs (by decide : 2≠0)))
    omega
  apply Nat.dvd_antisymm
  · apply radical_dvd_radical _ (by positivity)
    exact ⟨4,by ring⟩
  · rw [← radical_pow (2*k) (by decide : 3≠0)]
    apply radical_dvd_radical _ (by positivity)
    exact ⟨k^2,by ring⟩

theorem four_isogeny_abscissa {r s D h : ℚ} (hr : r≠0) (hs : s≠0)
    (hD : D≠0) (hdiff : r^2-s^2≠0) (eq : r^4+s^4=D*h^2) :
    let z := D*(r^2-s^2)^2/(r*s)^2
    z+6*D+8*D^2/z=(D*h*(r^2+s^2)/(r*s*(r^2-s^2)))^2 := by
  dsimp only
  field_simp
  ring_nf at *
  linear_combination (r^2+s^2)^2*eq

theorem loss_identity (H B R : ℝ) (hb : B≠0) : (H^4/B)*(B/R)=H^4/R := by
  field_simp

end IsogenyDenominator
#print axioms IsogenyDenominator.cancellation
#print axioms IsogenyDenominator.denominator
#print axioms IsogenyDenominator.loss_identity

#print axioms IsogenyDenominator.radical_denominator
#print axioms IsogenyDenominator.four_isogeny_abscissa
