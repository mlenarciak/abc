import WittSpinePredecessor

/-! # Reduction to one block intersecting the capacity threshold at each scale -/

namespace ABCHeight.WittArc.Spine

variable {p b h N A j a x d : ℕ} [Fact p.Prime]

lemma low_remove (hn : N = p^h*b+(x+A)) (hj : j < p^h) (hd : ¬ p ∣ N.choose j) :
    ¬ p ∣ (x+A).choose j := by
  rw [small_digits hj,hn,add_comm (p^h*b),Nat.add_mul_mod_self_left,
    ← small_digits hj] at hd
  exact hd

omit [Fact p.Prime] in
lemma least_shift (hd : ¬ p ∣ (x+A).choose j) (hx : 2*x < j) :
    ∃ a, 0 < a ∧ a ≤ j ∧ j ≤ 2*x+a ∧ (¬ p ∣ A.choose a) ∧
      ∀ t < a, ¬ p ∣ A.choose t → 2*x+t < j := by
  obtain ⟨r,t,he,hr,ht⟩ := binomial_split hd
  have hxr := binom_le hr
  have H : ∃ w, j ≤ 2*x+w ∧ ¬ p ∣ A.choose w := ⟨t,by omega,ht⟩
  let a := Nat.find H
  have ha : j ≤ 2*x+a ∧ ¬ p ∣ A.choose a := Nat.find_spec H
  have hu : a ≤ t := Nat.find_min' H ⟨by omega,ht⟩
  refine ⟨a,by omega,by omega,ha.1,ha.2,?_⟩
  intro u hu' ht'
  exact lt_of_not_ge fun hw => hu'.not_ge (Nat.find_min' H ⟨hw,ht'⟩)

lemma window (hj : ¬ p ∣ (x+A).choose j) (ha : ¬ p ∣ A.choose a)
    (hl : a ≤ j) (hu : j < a+x)
    (hv : p^d ∣ a) (hn : ¬ p^(d+1) ∣ a)
    (hmin : ∀ t < a, ¬ p ∣ A.choose t → 2*x+t < j) :
    x < p^d ∧ ∃ z, ¬ p ∣ x.choose z ∧ 2*x < p^d+z ∧ a+z ≤ j := by
  have hp := (Fact.out : p.Prime)
  have he : 0 < a := Nat.pos_of_ne_zero fun he => hn (he.symm ▸ dvd_zero _)
  have ht := Nat.le_of_dvd he hv
  have hA := Nat.mod_lt A (pow_pos hp.pos d)
  have hnn : 0 ≤ A%p^d := Nat.zero_le _
  have hm := hmin _ (show a-p^d+A%p^d < a by omega) (predecessor ha hv hn)
  have HX : x+A%p^d < p^d := by omega
  have HR : j-a < p^d := by omega
  have HW : (x+A)%p^d = x+A%p^d := by
    rw [← Nat.add_mod_mod,Nat.mod_eq_of_lt HX]
  have HJ : j%p^d = j-a := by
    conv => lhs; rw [← Nat.sub_add_cancel hl, Nat.add_mod, Nat.mod_eq_zero_of_dvd hv,
      Nat.mod_eq_of_lt HR, Nat.add_zero, Nat.mod_eq_of_lt HR]
  have hc := ((digits d).mp hj).1
  rw [HW,HJ] at hc
  obtain ⟨z,u,hzu,hz,hu'⟩ := binomial_split hc
  have hu'' := binom_le hu'
  exact ⟨by omega,z,hz,by omega,by omega⟩

end ABCHeight.WittArc.Spine
