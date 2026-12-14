import WittMeshPoint
import WittLucasUpper

/-!
# An exact region before the first breakpoint, at every full interval

For A the first normalized allowance, whenever the residue v of A
modulo p^(h-1) has capacity below p^h, the excess must be at least v.
-/

namespace ABCHeight.WittArc
variable {p b h N M e r n m : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

theorem LucasBounds.residue (H : LucasBounds p h b N M)
    (he : e ≤ h-1) (hc : lowerCapacity p h (p*(N%p^e)) < p^h) :
    (h+2)*(p^(h-1)*b)+N%p^e ≤ N+M := by
  obtain ⟨_,_,E,x,y,A,hE,hN,hxy,hg⟩ := H
  rw [hE]
  apply Nat.add_le_add_left
  by_contra! hcon
  have hd : p^e ∣ p^(h-1)*b := dvd_mul_of_dvd_left (pow_dvd_pow _ he) _
  have hx : N%p^e = x+A%p^e := by
    obtain ⟨t,ht⟩ := hd
    have hi : N%p^e = (x+A%p^e)%p^e := by rw [hN,ht,Nat.mul_add_mod,Nat.add_mod_mod]
    have hlt : x+A%p^e < p^e := by
      by_contra! hge
      have hh := Nat.mod_lt A (pow_pos (Fact.out : p.Prime).pos e)
      have hr : x+A%p^e = (x+A%p^e-p^e)+p^e := by omega
      rw [hr,Nat.add_mod_right] at hi
      have := Nat.mod_le (x+A%p^e-p^e) (p^e)
      omega
    rwa [Nat.mod_eq_of_lt hlt] at hi
  have hj : ¬ p ∣ A.choose (A%p^e) :=
    (reach_binomial_halfway (p := p) (T := A) (P := fun _ => True) e trivial
      (fun _ _ _ _ _ _ => trivial)).1
  have hc' : lowerCapacity p h (p*(x+A%p^e)) < p^h+p*y := by
    rw [← hx]
    omega
  have := (hg _ hj hc').2
  omega

theorem RegionPoint.lucas (hh : 0 < h) (H : RegionPoint k p h b r n m) :
    LucasBounds p h b ((n-r)/p) ((m-r)/p) := by
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb,hr⟩ := H
  have ht := lucas_upper (Q := Q) hh (fun _ h => (hQ _ h).1)
      (fun _ h => (hQ _ h).2) hm he hz
  rwa [hb,hr] at ht

theorem grid_iff_of_small (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hc : lowerCapacity p h (p*((n-r)/p%p^(h-1))) < p^h) :
    RegionPoint k p h b r n m ↔ FullGrid p h b r n m := by
  refine ⟨fun H => ?_,grid_possible hh hb hr⟩
  have B := H.lucas hh
  have he := B.residue le_rfl hc
  have hp := pow_pos (Fact.out : p.Prime).pos (h-1)
  have heq (w : ℕ) : w/p^h = w/p/p^(h-1) := by
    rw [Nat.div_div_eq_div_mul,← pow_succ',Nat.sub_add_cancel hh]
  rw [FullGrid,heq,heq]
  refine ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,(Nat.le_div_iff_mul_le hp).mpr ?_,?_⟩
  · rw [mul_comm]; exact B.1
  · rw [mul_comm]; exact B.2.1
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_left_comm]
  have hN := Nat.mod_add_div ((n-r)/p) (p^(h-1))
  have hM := Nat.mod_add_div ((m-r)/p) (p^(h-1))
  have hlt := Nat.mod_lt ((m-r)/p) hp
  by_contra! ht
  have hle : (n-r)/p/p^(h-1) + (m-r)/p/p^(h-1) < (h+2)*b := by
    by_contra! hu
    have hmul := Nat.mul_le_mul_left (p^(h-1)) hu
    rw [mul_add,mul_left_comm (p^(h-1)) (h+2)] at hmul
    omega
  have hmul := Nat.mul_le_mul_left (p^(h-1)) hle
  rw [Nat.mul_succ,mul_add,mul_left_comm (p^(h-1)) (h+2)] at hmul
  omega

end ABCHeight.WittArc
