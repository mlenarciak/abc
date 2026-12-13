import WeightedDefs

namespace WeightedABC
open UniqueFactorizationMonoid

private theorem rad_extra (n k : ℕ) (hk : k ≠ 0) :
    radical (n*k) ≤ k*radical n := by
  calc
    _ ≤ radical n * radical k := Nat.le_of_dvd (by positivity) radical_mul_dvd
    _ ≤ radical n*k := Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hk)
    _ = _ := Nat.mul_comm ..

private theorem mkChart {x y z a b c : ℕ} (hy : 0<y) (hlt : y<x)
    (hc : x.Coprime y) (bound : x≤c) (size : c≤2*x)
    (perm : x*y*z=a*b*c) (rel : z=x-y ∨ z=x+y)
    (mode : (Odd x ∧ Odd y ∧ ¬3∣x ∧ ¬3∣y) ∨
      (x%2≠y%2 ∧ ((3∣x ∧ ¬3∣y) ∨ (¬3∣x ∧ 3∣y)))) :
    ∃ r s, Allowed r s ∧ c≤2*r ∧ r≤2*c ∧ J r s ≤ (8*c)*radical (a*b*c) := by
  obtain ⟨k,hk,hprod,hkb⟩ : ∃ k : ℕ, 0<k ∧ (x-y)*(x+y)=z*k ∧ k≤2*c := by
    rcases rel with h|h
    · exact ⟨x+y,by omega,by rw [h],by omega⟩
    · exact ⟨x-y,by omega,by rw [h,Nat.mul_comm],by omega⟩
  rcases mode with ⟨ox,oy,ux,uy⟩ | ⟨par,tr⟩
  · refine ⟨x,y,⟨hy,hlt,hc,ox,oy,ux,uy⟩,size,by omega,?_⟩
    unfold J
    have eq : x*y*(x-y)*(x+y) = (a*b*c)*k := by
      rw [←perm, Nat.mul_assoc (x*y) (x-y), hprod]; ring
    rw [eq]
    exact (rad_extra _ _ hk.ne').trans (Nat.mul_le_mul_right _ (by omega))
  · have os : Odd (x-y) := by rw [Nat.odd_iff]; omega
    have orr : Odd (x+y) := by rw [Nat.odd_iff]; omega
    have co : (x+y).Coprime (x-y) := by
      apply Nat.coprime_of_dvd
      intro q hq h1 h2
      have hxy : q ∣ 2*y := by
        have := Nat.dvd_sub h1 h2
        rwa [show x+y-(x-y)=2*y by omega] at this
      rcases hq.dvd_mul.mp hxy with hh|hh
      · have : q=2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hh
        subst q; omega
      · have hx : q∣x := (Nat.dvd_add_iff_left hh).mpr h1
        have hu := Nat.dvd_gcd hx hh
        rw [hc.gcd_eq_one] at hu
        exact hq.not_dvd_one hu
    refine ⟨x+y,x-y,⟨by omega,by omega,co,orr,os,by omega,by omega⟩,by omega,by omega,?_⟩
    unfold J
    rw [show x+y-(x-y)=2*y by omega, show x+y+(x-y)=2*x by omega]
    have eq : (x+y)*(x-y)*(2*y)*(2*x) = (a*b*c)*(4*k) := by
      calc _ = (x*y)*((x-y)*(x+y))*4 := by ring
           _ = _ := by rw [hprod,←perm];ring
    rw [eq]
    exact (rad_extra _ _ (by omega)).trans (Nat.mul_le_mul_right _ (by omega))

private theorem pick {x y z a b c : ℕ} (hx : 0<x) (hy : 0<y) (hne : x≠y)
    (hc : x.Coprime y) (bx : x≤c) (byy : y≤c) (bc : c≤x+y)
    (perm : x*y*z=a*b*c) (rel : x+y=z ∨ x+z=y ∨ y+z=x)
    (mode : (x%2=1 ∧ y%2=1 ∧ ¬3∣x ∧ ¬3∣y) ∨
      (x%2≠y%2 ∧ ((3∣x ∧ ¬3∣y) ∨ (¬3∣x ∧ 3∣y)))) :
    ∃ r s, Allowed r s ∧ c≤2*r ∧ r≤2*c ∧ J r s ≤ (8*c)*radical (a*b*c) := by
  by_cases order : y<x
  · apply mkChart hy order hc bx (by omega) perm (by omega)
    simpa only [Nat.odd_iff] using mode
  · apply mkChart hx (by omega : x<y) hc.symm byy (by omega) (by simpa only [Nat.mul_comm y x] using perm)
      (by omega)
    simp only [Nat.odd_iff]
    omega

theorem chart_bound {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b)
    (sum : a+b=c) (big : 2<c) :
    ∃ r s, Allowed r s ∧ c≤2*r ∧ r≤2*c ∧ J r s ≤ (8*c)*radical (a*b*c) := by
  have ac : a.Coprime c := by rw [←sum]; simpa using hc
  have bc : b.Coprime c := by rw [←sum,Nat.add_comm]; simpa using hc.symm
  have ne : a≠b := by
    rintro rfl
    have := hc.gcd_eq_one
    simp at this
    omega
  have ca : 0<c := by omega
  have exc {x y : ℕ} (h : x.Coprime y) {p : ℕ} (hp : p.Prime) :
      ¬(p∣x ∧ p∣y) := by
    rintro ⟨l,r⟩
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd l r)
  have := exc hc Nat.prime_two
  have := exc hc (by decide : Nat.Prime 3)
  have := exc ac (by decide : Nat.Prime 3)
  have := exc bc (by decide : Nat.Prime 3)
  let mode (x y : ℕ) := (x%2=1 ∧ y%2=1 ∧ ¬3∣x ∧ ¬3∣y) ∨
      (x%2≠y%2 ∧ ((3∣x ∧ ¬3∣y) ∨ (¬3∣x ∧ 3∣y)))
  have table : ∀ i j k : Fin 6, (i.val+j.val)%6=k.val →
      ¬(2∣i.val ∧ 2∣j.val) → ¬(3∣i.val ∧ 3∣j.val) →
      mode i.val j.val ∨ mode i.val k.val ∨ mode j.val k.val := by decide
  have tab := table ⟨a%6,Nat.mod_lt _ (by decide)⟩ ⟨b%6,Nat.mod_lt _ (by decide)⟩
      ⟨c%6,Nat.mod_lt _ (by decide)⟩ (by simp only [←Nat.add_mod,sum])
      (by dsimp;omega) (by dsimp;omega)
  have choices : mode a b ∨ mode a c ∨ mode b c := by
    simpa only [mode,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (by decide : 2∣6),
      Nat.mod_mod_of_dvd _ (by decide : 3∣6)] using tab
  rcases choices with h|h|h
  · exact pick ha hb ne hc (by omega) (by omega) (by omega) rfl (Or.inl sum) h
  · exact pick ha ca (by omega) ac (by omega) (by omega) (by omega)
      (by ring : a*c*b=a*b*c) (Or.inr (Or.inl sum)) h
  · exact pick hb ca (by omega) bc (by omega) (by omega) (by omega)
      (by ring : b*c*a=a*b*c) (Or.inr (Or.inl (by omega))) h

#print axioms chart_bound
end WeightedABC
