import WittSpineScaled

/-! # The digitwise predecessor of a nonzero Lucas subindex -/

namespace ABCHeight.WittArc.Spine

variable {p A j d : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma binom_le (hj : ¬ p ∣ A.choose j) : j ≤ A := by
  by_contra! h
  exact hj (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)

lemma decrement (hj : ¬ p ∣ A.choose j) (hu : ¬ p ∣ j) :
    ¬ p ∣ A.choose (j-1) := by
  have hp := (Fact.out : p.Prime)
  have he : 0 < j%p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hu)
  obtain ⟨hl,hh⟩ := (show (¬ p ∣ (A%p).choose (j%p)) ∧ (¬ p ∣ (A/p).choose (j/p)) by
    simpa only [pow_one] using (digits 1).mp hj)
  have him := binom_le hl
  have hd := binomial_digit (T := A) hh (show j%p-1 ≤ A%p by omega)
  have hdiv := Nat.mod_add_div j p
  rwa [show j%p-1+p*(j/p)=j-1 by omega] at hd

lemma predecessor (hj : ¬ p ∣ A.choose j) (hv : p^d ∣ j) (hu : ¬ p^(d+1) ∣ j) :
    ¬ p ∣ A.choose (j-p^d+A%p^d) := by
  have hp := (Fact.out : p.Prime)
  have hh : ¬ p ∣ j/p^d := by
    intro hd
    apply hu
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq (Nat.mul_div_cancel' hv))
  have hl := decrement ((digits d).mp hj).2 hh
  have he : j-p^d+A%p^d = A%p^d+p^d*(j/p^d-1) := by
    rw [Nat.mul_sub,Nat.mul_div_cancel' hv,mul_one,add_comm]
  rw [digits d,he,Nat.add_mul_mod_self_left,Nat.mod_mod,
    Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos _)),zero_add,Nat.choose_self]
  exact ⟨hp.not_dvd_one,hl⟩

omit [Fact p.Prime] in
lemma digit_level {h : ℕ} (hj : 0 < j) (ht : j < p^h) :
    ∃ d, d+1 ≤ h ∧ p^d ∣ j ∧ ¬ p^(d+1) ∣ j := by
  have H : ∃ w, ¬ p^w ∣ j :=
    ⟨h,fun hd => ht.not_ge (Nat.le_of_dvd hj hd)⟩
  let w := Nat.find H
  have hw : ¬ p^w ∣ j := Nat.find_spec H
  have hu : w ≤ h := Nat.find_min' H (fun hd => ht.not_ge (Nat.le_of_dvd hj hd))
  have hv : w ≠ 0 := by intro hf; rw [hf,pow_zero] at hw; exact hw (one_dvd _)
  have hl : p^(w-1) ∣ j := by
    by_contra h
    have hh : w ≤ w-1 := Nat.find_min' H h
    omega
  exact ⟨w-1,by omega,hl,by rw [Nat.sub_add_cancel (by omega : 1 ≤ w)]; exact hw⟩

end ABCHeight.WittArc.Spine
