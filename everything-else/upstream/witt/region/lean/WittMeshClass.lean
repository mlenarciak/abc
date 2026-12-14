import WittMeshFine
import WittStretchCut

/-! # The degree region on the minimum-sum line at every length -/

namespace ABCHeight.WittArc
variable {p b h N M e r n m d : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

lemma RegionPoint.ends (H : RegionPoint k p h b r n m) (hh : 0 < h) :
    r+p^h*b ≤ n ∧ r+p^h*b ≤ m := by
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb,hr⟩ := H
  have B := sharp_residue (fun _ h => (hQ _ h).1)
    (fun _ h => (hQ _ h).2) hm he hz hh
  dsimp only at B
  rw [hb,hr,← mul_assoc p,← pow_succ',Nat.sub_add_cancel hh] at B
  exact ⟨B.1,B.2.1⟩

lemma grid_ends (hd : d ≤ h) (he : r+p^h*b ≤ n) : p^(h-d)*b ≤ (n-r)/p^d := by
  rw [Nat.le_div_iff_mul_le (pow_pos (Fact.out : p.Prime).pos _),mul_right_comm,
    ← pow_add,Nat.sub_add_cancel hd]
  omega

theorem RegionPoint.grid (H : RegionPoint k p h b r n m) (hd : d ≤ h)
    (hd0 : 0 < d) (hs : d ≤ p^(h-d)) : FineGrid p h d b r n m := by
  obtain ⟨hn',hm'⟩ := H.ends (hd0.trans_le hd)
  refine ⟨grid_ends hd hn',grid_ends hd hm',?_⟩
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb,hr⟩ := H
  have A := sharp_power_exact (fun _ h => (hQ _ h).1) (fun _ h => (hQ _ h).2)
    hm he hz hd0 hd hs
  rwa [hb,hr] at A

theorem fine_iff (hd : d ≤ h) (hd0 : 0 < d) (hs : d ≤ p^(h-d))
    (hf : p^(h-d) ≤ d+1) (hb : 0 < b) (hr : r < p) :
    RegionPoint k p h b r n m ↔ FineGrid p h d b r n m :=
  ⟨fun H => H.grid hd hd0 hs,fine_possible hd hf (hd0.trans_le hd) hb hr⟩

theorem tight_iff (hd : d ≤ h) (hd0 : 0 < d) (hs : d < p^(h-d+1))
    (hf : p^(h-d) ≤ d+1) (hb : 0 < b) (hr : r < p)
    (ht : n+m = (h+2)*(p^h*b)+2*r) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧ p^d ∣ n-r ∧ p^d ∣ m-r := by
  have hh := hd0.trans_le hd
  constructor
  · intro H
    obtain ⟨hn,hm⟩ := H.ends hh
    refine ⟨hn,hm,?_⟩
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
    rw [show h-e.succ+1=h-e by omega] at hs
    exact H.tight_div hd hs ht
  · rintro ⟨hn,hm,hu,hv⟩
    refine fine_possible hd hf hh hb hr ⟨grid_ends hd hn,grid_ends hd hm,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fact.out : p.Prime).pos d)
    rw [mul_add,Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hv,
      mul_left_comm,← mul_assoc (p^d),← pow_add,Nat.add_sub_of_le hd]
    omega

theorem precision_exists (hh : 0 < h) :
    ∃ d, 0 < d ∧ d ≤ h ∧ d < p^(h-d+1) ∧ p^(h-d) ≤ d+1 := by
  have hx : ∃ t, p^(h-t) ≤ t+1 := ⟨h,by rw [Nat.sub_self,pow_zero]; omega⟩
  let d := Nat.find hx
  have hd : p^(h-d) ≤ d+1 := Nat.find_spec hx
  have hle : d ≤ h := Nat.find_min' hx (by rw [Nat.sub_self,pow_zero]; omega)
  have hpos : 0 < d := by
    by_contra! hdu
    rw [show d=0 by omega,Nat.sub_zero,zero_add] at hd
    exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.ne').not_ge hd
  have ht := Nat.find_min hx (show d-1 < d by omega)
  rw [show h-(d-1)=h-d+1 by omega,Nat.sub_add_cancel hpos] at ht
  exact ⟨d,hpos,hle,lt_of_not_ge ht,hd⟩

end ABCHeight.WittArc
