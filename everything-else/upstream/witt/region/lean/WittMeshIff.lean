import WittMeshCapacity

/-! # Exact criteria for necessity and sufficiency of the rounded region -/

namespace ABCHeight.WittArc
variable {p b h N M e r n m d : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

lemma grid_not_sufficient (hd : d ≤ h) (hd0 : 0 < d) (hf : d+1 < p^(h-d)) (hb : 0 < b) :
    ∃ n m, FineGrid p h d b r n m ∧ ¬ RegionPoint k p h b r n m := by
  have hp := (Fact.out : p.Prime)
  have he : d < h := by
    by_contra! hle
    rw [Nat.sub_eq_zero_of_le hle,pow_zero] at hf
    omega
  have hK : 0 < p^h*b := Nat.mul_pos (pow_pos hp.pos _) hb
  have hu : p^d ≤ p^h*b := (Nat.pow_le_pow_right hp.pos hd).trans
    (Nat.le_mul_of_pos_right _ hb)
  have hL : p^h*b+p^d ≤ (h+1)*(p^h*b) := by
    rw [add_mul,one_mul]
    have hx : p^h*b ≤ h*(p^h*b) := Nat.le_mul_of_pos_left _ (hd0.trans_le hd)
    omega
  refine ⟨r+p^h*b+p^d,r+(h+1)*(p^h*b)-p^d,?_,?_⟩
  · have hleft := grid_ends hd (Nat.le_add_right (r+p^h*b) (p^d))
    have hright := grid_ends hd (show r+p^h*b ≤ r+(h+1)*(p^h*b)-p^d by omega)
    refine ⟨hleft,hright,?_⟩
    have hu' : p^d ∣ p^h*b := dvd_mul_of_dvd_left (pow_dvd_pow p hd) _
    have hl : p^d ∣ r+p^h*b+p^d-r := by
      rw [show r+p^h*b+p^d-r=p^h*b+p^d by omega]
      exact dvd_add hu' (dvd_refl _)
    have hr : p^d ∣ r+(h+1)*(p^h*b)-p^d-r := by
      rw [show r+(h+1)*(p^h*b)-p^d-r=(h+1)*(p^h*b)-p^d by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hu' _) (dvd_refl _)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos d)
    rw [mul_add,Nat.mul_div_cancel' hl,Nat.mul_div_cancel' hr,
      mul_left_comm,← mul_assoc (p^d),← pow_add,Nat.add_sub_of_le hd,
      show h+2=h+1+1 by omega,add_mul (h+1) 1,one_mul]
    omega
  · intro H
    have ht : r+p^h*b+p^d+(r+(h+1)*(p^h*b)-p^d) = (h+2)*(p^h*b)+2*r := by
      rw [show h+2 = h+1+1 by omega,add_mul (h+1) 1,one_mul]
      omega
    have hl := (H.tight_div he hf ht).1
    rw [show r+p^h*b+p^d-r=p^h*b+p^d by omega] at hl
    have hx : p^(d+1) ∣ p^h*b := dvd_mul_of_dvd_left (pow_dvd_pow p he) _
    have hs := Nat.le_of_dvd (pow_pos hp.pos _) ((Nat.dvd_add_right hx).mp hl)
    exact (Nat.pow_lt_pow_right hp.one_lt d.lt_succ_self).not_ge hs

theorem grid_necessary_iff (hd : d ≤ h) (hd0 : 0 < d) (hb : 0 < b) (hr : r < p) :
    (∀ n m, RegionPoint k p h b r n m → FineGrid p h d b r n m) ↔ d ≤ p^(h-d) := by
  refine ⟨?_,fun hs _ _ H => H.grid hd hd0 hs⟩
  intro H
  by_contra! hu
  obtain ⟨n,m,G,L⟩ := grid_not_necessary (k := k) hd hu hb hr
  exact L (H n m G)

theorem grid_sufficient_iff (hd : d ≤ h) (hd0 : 0 < d) (hb : 0 < b) (hr : r < p) :
    (∀ n m, FineGrid p h d b r n m → RegionPoint k p h b r n m) ↔ p^(h-d) ≤ d+1 := by
  refine ⟨?_,fun hs _ _ H => fine_possible hd hs (hd0.trans_le hd) hb hr H⟩
  intro H
  by_contra! hu
  obtain ⟨n,m,G,L⟩ := grid_not_sufficient (k := k) (r := r) hd hd0 hu hb
  exact L (H n m G)

theorem grid_classification (hd : d ≤ h) (hd0 : 0 < d) (hb : 0 < b) (hr : r < p) :
    (∀ n m, RegionPoint k p h b r n m ↔ FineGrid p h d b r n m) ↔
      d ≤ p^(h-d) ∧ p^(h-d) ≤ d+1 := by
  exact ⟨fun H => ⟨(grid_necessary_iff hd hd0 hb hr).mp (fun n m => (H n m).mp),
    (grid_sufficient_iff hd hd0 hb hr).mp (fun n m => (H n m).mpr)⟩,
    fun ⟨hs,hf⟩ _ _ => fine_iff hd hd0 hs hf hb hr⟩

end ABCHeight.WittArc
