import WittMeshTight

/-! # Exact equality precision and the three-coordinate region -/

namespace ABCHeight.WittArc
variable {p b h N M e r n m : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

theorem tight_div_failure (hb : 0 < b) (hr : r < p) (he : e < h)
    (hlarge : p^(h-e) ≤ e+1) :
    ∃ n m, RegionPoint k p h b r n m ∧ n+m = (h+2)*(p^h*b)+2*r ∧ ¬ p^(e+1) ∣ n-r := by
  have hc : p^h ≤ lowerCapacity p h (p^e) :=
    le_of_not_gt (fun hl => hlarge.not_gt ((capacity_pow_lt he).mp hl))
  obtain ⟨Q,R,z,hft,hn,hm,hp,hz,hb',hr'⟩ :=
    (first_iff (k := k) (p := p) (h := h) (by omega) hb hr he.le (dvd_refl _)).mpr hc
  refine ⟨r+p^h*b+p^e,r+(h+1)*(p^h*b)-p^e,⟨Q,R,z,?_,?_,hp,hz,hb',hr'⟩,?_,?_⟩
  · exact fun y hy => ⟨hft _ hy,hn _ hy⟩
  · intro y hy
    have := hm _ hy
    omega
  · have hs := Nat.pow_le_pow_right (Fact.out : p.Prime).pos he.le
    have ht := Nat.le_mul_of_pos_right (p^h) hb
    rw [show h+2 = h+1+1 by omega,add_mul (h+1) 1,one_mul]
    have : p^h*b ≤ (h+1)*(p^h*b) := Nat.le_mul_of_pos_left (p^h*b) (by omega)
    omega
  · rw [show r+p^h*b+p^e-r = p^h*b+p^e by omega]
    have hdiv : p^(e+1) ∣ p^h*b := dvd_mul_of_dvd_left (pow_dvd_pow p he) _
    intro hd
    have hs : p^(e+1) ≤ p^e :=
      Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) ((Nat.dvd_add_right hdiv).mp hd)
    exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt e.lt_succ_self).not_ge hs

theorem tight_div_iff (hb : 0 < b) (hr : r < p) (he : e < h) :
    (∀ n m, RegionPoint k p h b r n m → n+m = (h+2)*(p^h*b)+2*r →
      p^(e+1) ∣ n-r ∧ p^(e+1) ∣ m-r) ↔ e+1 < p^(h-e) := by
  constructor
  · intro H
    by_contra! hlarge
    obtain ⟨n,m,hp,ht,hl⟩ := tight_div_failure (k := k) hb hr he hlarge
    exact hl (H n m hp ht).1
  · intro hsmall _ _ H ht
    exact H.tight_div he hsmall ht

theorem three_iff (hb : 0 < b) (hr : r < p) :
    RegionPoint k p 1 b r n m ↔
      b ≤ (n-r)/p ∧ b ≤ (m-r)/p ∧ 3*b ≤ (n-r)/p+(m-r)/p := by
  have hs : lowerCapacity p 1 (p*((n-r)/p%p^(1-1))) < p^1 := by
    simpa [lowerCapacity,Nat.mod_one] using (Fact.out : p.Prime).pos
  simpa only [FullGrid,pow_one] using (grid_iff_of_small (k := k) (by decide : 0 < 1) hb hr hs)

end ABCHeight.WittArc
