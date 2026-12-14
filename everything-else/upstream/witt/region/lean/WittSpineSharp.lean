import WittSpineGuard

/-!
# Sharpness of the finite certificate for this method

If the guard fails, the shifted necessary conditions alone do not
imply the sufficient condition. No polynomial counterexample is asserted.
-/

namespace ABCHeight.WittArc

open Spine
variable {p b h : ℕ} [Fact p.Prime]

lemma Spine.low_zero {d a j : ℕ} (ha : p^d ∣ a)
    (hj : ¬ p ∣ a.choose j) : p^d ∣ j := by
  have hh := binom_le ((digits d).mp hj).1
  rw [Nat.mod_eq_zero_of_dvd ha] at hh
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hh)

lemma Spine.add_digit {d a x z : ℕ} (ha : p^d ∣ a) (hx : x < p^d)
    (hz : ¬ p ∣ x.choose z) : ¬ p ∣ (x+a).choose (a+z) := by
  have hp := (Fact.out : p.Prime)
  have ht := (binom_le hz).trans_lt hx
  obtain ⟨w,rfl⟩ := ha
  rw [digits d, add_comm (_ * w), Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_left _ _ (pow_pos hp.pos _), Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
    Nat.div_eq_of_lt hx,Nat.div_eq_of_lt ht, Nat.choose_self]
  exact ⟨hz,hp.not_dvd_one⟩

theorem window_guard_iff (hb : 0 < b) :
    WindowGuard p h ↔ (∀ N M, LucasBounds p h b N M → ScaledBudget p h b N M) := by
  refine ⟨fun W _ _ H => H.scaled W, ?_⟩
  intro G d hd a ha hv hn x hx z hz hu hf
  by_contra! hbad
  have hpos : 0 < a := Nat.pos_of_ne_zero fun ht => hn (ht.symm ▸ dvd_zero _)
  have hQ := Nat.le_of_dvd hpos hv
  have hK := pow_dvd_pow p (show d ≤ h-1 by omega)
  have hc := Nat.le_of_dvd (show 0 < p^(h-1)-a by omega) (Nat.dvd_sub hK hv)
  have hs := binom_le hz
  let L := p^(h-1)*b
  let E := a+z-1
  let N := L+(x+a)
  let M := (h+2)*L+E-N
  have hL : p^(h-1) ≤ L := Nat.le_mul_of_pos_right _ hb
  have hh : L ≤ h*L := Nat.le_mul_of_pos_left _ (by omega)
  have hn' : N+L ≤ (h+2)*L+E := by
    rw [add_mul]
    unfold N
    omega
  have he : N+M = (h+2)*L+E := by unfold M; omega
  have HX : LucasBounds p h b N M := by
    change L ≤ N ∧ L ≤ M ∧ _
    refine ⟨Nat.le_add_right _ _,by omega,E,x,x,a,he,rfl,?_,?_⟩
    · unfold E; omega
    intro t ht ht'
    have hlt : t < a := by
      by_contra! h
      rw [add_comm a] at hbad
      exact ht'.not_ge (hbad.trans (lowerCapacity_mono p _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_left h _))))
    have hw := low_zero hv ht
    have hu' := Nat.le_of_dvd (show 0 < a-t by omega) (Nat.dvd_sub hv hw)
    unfold E
    omega
  have hj : a+z < p^(h-1) := by omega
  have hb' : ¬ p ∣ N.choose (a+z) := by
    change ¬ p ∣ (p^(h-1)*b+(x+a)).choose (a+z)
    rw [small_digits hj,add_comm (p^(h-1)*b),Nat.add_mul_mod_self_left,← small_digits hj]
    exact add_digit hv hx hz
  have hm := G N M HX _ hj hb' hf
  change (h+2)*L+(a+z) ≤ N+M at hm
  rw [he] at hm
  unfold E at hm
  omega

end ABCHeight.WittArc
