import Mathlib

/-!
# An elementary local descent for eight triples of linear forms

We work in homogeneous coordinates. For a point x/d > A put
y = x - A*d and z = x + B*d. Suppose x*y*z*d is a square.
The only local computation in this file uses square residues modulo 16.
-/

namespace FourMarks

variable {A B x y z d g : ℕ}

def Good (A B : ℕ) : Prop :=
  (A=1 ∧ B=1) ∨ (A=2 ∧ B=1) ∨ (A=1 ∧ B=2) ∨ (A=3 ∧ B=3) ∨
  (A=3 ∧ B=1) ∨ (A=4 ∧ B=2) ∨ (A=8 ∧ B=1) ∨ (A=3 ∧ B=4)

theorem Good.bounds (h : Good A B) :
    0 < A ∧ A ≤ 8 ∧ 0 < B ∧ B ≤ 3*A ∧ A*B ∣ 42^3 ∧ A*(A+B) ∣ 42^3 ∧ B*(A+B) ∣ 42^3 := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

structure Ray (A B x y z d : ℕ) : Prop where
  hd : 0 < d
  hy : 0 < y
  ex : x = y + A*d
  ez : z = x + B*d

theorem Ray.hx (h : Ray A B x y z d) : 0 < x := by have := h.hy; have := h.ex; omega

theorem Ray.hz (h : Ray A B x y z d) : 0 < z := by have := h.hx; have := h.ez; omega

def Split (x y z d : ℕ) : Prop :=
  IsSquare (x*d) ∧ IsSquare (y*d) ∧ IsSquare (z*d)

theorem Ray.other (h : Ray A B x y z d) (hp : 0 < A) :
    Ray A B (A*z) (A*(A+B)*d) ((A+B)*x) y := by
  have hd := h.hd
  exact ⟨h.hy,by positivity,by rw [h.ez,h.ex]; ring,by rw [h.ez,h.ex]; ring⟩

theorem cancel_square (hg : 0 < g) (h : IsSquare (g^2*x)) : IsSquare x := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp h
  have hd : g ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (hr ▸ Nat.dvd_mul_right _ _)
  obtain ⟨s,rfl⟩ := hd
  rw [mul_pow] at hr
  exact (isSquare_iff_exists_sq _).mpr ⟨s,Nat.mul_left_cancel (pow_pos hg _) hr⟩

theorem square_factor {s r : ℕ} (hx : 0 < x) (h : IsSquare (x*y))
    (e : x = s*r^2) (hs : Squarefree s) : s ∣ y := by
  have hr : 0 < r := by by_contra! h0; rw [e,show r=0 by omega] at hx; simp at hx
  rw [e,show s*r^2*y=r^2*(s*y) by ring] at h
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp (cancel_square hr h)
  have hd : s ∣ t := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (ht ▸ Nat.dvd_mul_right _ _)
  obtain ⟨w,rfl⟩ := hd
  exact ⟨w^2, Nat.mul_left_cancel (Nat.pos_of_ne_zero hs.ne_zero) (ht.trans (by ring))⟩

theorem coprime_square (hx : 0 < x) (hc : x.Coprime y) (h : IsSquare (x*y)) :
    IsSquare x := by
  obtain ⟨s,r,he,hs⟩ := Nat.sq_mul_squarefree x
  rw [mul_comm] at he
  have hd := square_factor hx h he.symm hs
  have h1 := (Nat.Coprime.of_dvd_left (show s ∣ x from ⟨_,he.symm⟩) hc).eq_one_of_dvd hd
  rw [← he,h1,one_mul]
  exact IsSquare.sq _

/-- The divisors of 42. The primes 2, 3 and 7 include every
prime divisor of A, B and A+B for the eight cases. -/
def val : Fin 8 → ℕ := ![1,2,3,6,7,14,21,42]

private theorem index {a : ℕ} (h : a ∣ 42) : ∃ i : Fin 8, val i = a := by
  have aux : ∀ i : Fin 43, i.val ∣ 42 → ∃ j : Fin 8, val j = i.val := by decide +kernel
  exact aux ⟨a,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h

/-- Two possible square classes, tested first by divisibility and
then by the square residues 0,1,4,9 modulo 16. -/
abbrev Check (A B : ℕ) : Prop :=
  ∀ s t r : Fin 8,
    (val s) ∣ A*B → (val t) ∣ A*(A+B) → (val r) ∣ B*(A+B) →
    IsSquare ((val s)*(val t)*(val r)) →
    ((val s)=1 ∧ (val t)=1 ∧ (val r)=1) ∨
    (IsSquare (A*(val r)*(val t)) ∧ IsSquare (A*(A+B)*(val t)) ∧ IsSquare ((A+B)*(val s)*(val t))) ∨
    ∀ i j k l : Fin 4,
      ((val s)*i.val^2)%2 ≠ 0 ∨ (j.val^2)%2 ≠ 0 →
      ((val s)*i.val^2)%16 = ((val t)*k.val^2 + A*j.val^2)%16 →
      ((val r)*l.val^2)%16 ≠ ((val s)*i.val^2 + B*j.val^2)%16

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem Good.check (h : Good A B) : Check A B := by
  unfold Check
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

theorem square_residue (x : ℕ) : ∃ i : Fin 4, x^2 ≡ i.val^2 [MOD 16] := by
  have aux : ∀ a : Fin 16, ∃ i : Fin 4, a.val^2 % 16 = i.val^2 % 16 := by decide
  obtain ⟨i,hi⟩ := aux ⟨x%16, Nat.mod_lt _ (by decide)⟩
  exact ⟨i,(Nat.pow_mod x 2 16).trans hi⟩

private theorem Ray.kernel_divisors {s t r : ℕ} (h : Ray A B x y z d)
    (hc : x.Coprime d) (hs : s ∣ x) (ht : t ∣ y) (hr : r ∣ z)
    (hs' : s ∣ y*z) (ht' : t ∣ x*z) (hr' : r ∣ x*y) :
    s ∣ A*B ∧ t ∣ A*(A+B) ∧ r ∣ B*(A+B) := by
  have hy : y.Coprime d := (Nat.coprime_add_mul_right_left ..).mp (h.ex ▸ hc)
  have hz : z.Coprime d := by rw [h.ez,Nat.coprime_add_mul_right_left]; exact hc
  have hz' : z = y + (A+B)*d := by rw [h.ez,h.ex]; ring
  refine ⟨?_,?_,?_⟩
  · apply ((Nat.Coprime.of_dvd_left hs hc).pow_right 2).dvd_of_dvd_mul_right
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have e := (ZMod.natCast_eq_zero_iff ..).mpr hs
    have he := (ZMod.natCast_eq_zero_iff ..).mpr hs'
    rw [h.ez] at he
    push_cast at he ⊢
    rw [e,zero_add] at he
    rw [h.ex] at e
    push_cast at e
    rw [eq_neg_of_add_eq_zero_left e] at he
    linear_combination -he
  · apply ((Nat.Coprime.of_dvd_left ht hy).pow_right 2).dvd_of_dvd_mul_right
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have e := (ZMod.natCast_eq_zero_iff ..).mpr ht
    have he := (ZMod.natCast_eq_zero_iff ..).mpr ht'
    rw [hz',h.ex] at he
    push_cast at he ⊢
    rw [e,zero_add,zero_add] at he
    linear_combination he
  · apply ((Nat.Coprime.of_dvd_left hr hz).pow_right 2).dvd_of_dvd_mul_right
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have e := (ZMod.natCast_eq_zero_iff ..).mpr hr
    have he := (ZMod.natCast_eq_zero_iff ..).mpr hr'
    have ex := e
    rw [h.ez] at ex
    rw [hz'] at e
    push_cast at he e ex ⊢
    rw [eq_neg_of_add_eq_zero_left e,eq_neg_of_add_eq_zero_left ex] at he
    linear_combination he

private theorem residue {a : ℕ} (r : ℕ) {x : ℕ} (h : x = a*r^2) :
    ∃ i : Fin 4, x ≡ a*i.val^2 [MOD 16] := by
  obtain ⟨i,hi⟩ := square_residue r
  exact ⟨i,h ▸ hi.mul_left a⟩

private theorem impossible_residues (h : Ray A B x y z d) (hc : x.Coprime d)
    {s t r : ℕ} {u v w l : ℕ}
    (h₁ : x = s*u^2) (h₂ : y = t*v^2) (h₃ : z = r*w^2) (h₄ : d = l^2)
    (hno : ∀ i j k l : Fin 4,
      (s*i.val^2)%2 ≠ 0 ∨ (j.val^2)%2 ≠ 0 →
      (s*i.val^2)%16 = (t*k.val^2 + A*j.val^2)%16 →
      (r*l.val^2)%16 ≠ (s*i.val^2 + B*j.val^2)%16) : False := by
  obtain ⟨i,hi⟩ := residue _ h₁
  obtain ⟨j,hj⟩ := square_residue l
  obtain ⟨b,hb⟩ := residue _ h₂
  obtain ⟨c,hc'⟩ := residue _ h₃
  rw [← h₄] at hj
  have hpar : (s*i.val^2)%2 ≠ 0 ∨ (j.val^2)%2 ≠ 0 := by
    have hx : x%2 = (s*i.val^2)%2 := hi.of_dvd (by decide : 2 ∣ 16)
    have hd : d%2 = (j.val^2)%2 := hj.of_dvd (by decide : 2 ∣ 16)
    by_contra! hbad
    exact Nat.not_coprime_of_dvd_of_dvd Nat.prime_two.one_lt
      (by omega : 2 ∣ x) (by omega : 2 ∣ d) hc
  apply hno i j b c hpar
  · exact hi.symm.trans (h.ex.symm ▸ hb.add (hj.mul_left A) :
      x ≡ t*b.val^2 + A*j.val^2 [MOD 16])
  · exact hc'.symm.trans (h.ez.symm ▸ hi.add (hj.mul_left B) :
      z ≡ s*i.val^2 + B*j.val^2 [MOD 16])

private theorem support {a : ℕ} (hs : Squarefree a) (hd : a ∣ 42^3) : a ∣ 42 :=
  (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp hd

private theorem pair_square {a b c u v : ℕ} (h : IsSquare (a*b*c)) :
    IsSquare (a*(b*u^2)*(c*v^2)) := by
  rw [show a*(b*u^2)*(c*v^2) = a*b*c*(u*v)^2 by ring]
  exact h.mul (IsSquare.sq _)

/-- The two alternatives at a primitive fraction. -/
theorem local_split (hg : Good A B) (h : Ray A B x y z d) (hc : x.Coprime d)
    (hs : IsSquare (x*y*z*d)) :
    Split x y z d ∨ Split (A*z) (A*(A+B)*d) ((A+B)*x) y := by
  have hy : y.Coprime d := (Nat.coprime_add_mul_right_left ..).mp (h.ex ▸ hc)
  have hz : z.Coprime d := by rw [h.ez,Nat.coprime_add_mul_right_left]; exact hc
  have hds := coprime_square h.hd ((hc.mul_left hy).mul_left hz).symm
    (by rw [mul_comm]; exact hs)
  obtain ⟨l,hl⟩ := (isSquare_iff_exists_sq _).mp hds
  have hxyz : IsSquare (x*y*z) := by
    rw [hl,mul_comm _ (l^2)] at hs
    exact cancel_square (by have := h.hd; by_contra! h0; rw [hl,show l=0 by omega] at this;
                            simp at this) hs
  obtain ⟨s,u,hu,hss⟩ := Nat.sq_mul_squarefree x
  obtain ⟨t,v,hv,htt⟩ := Nat.sq_mul_squarefree y
  obtain ⟨r,w,hw,hrr⟩ := Nat.sq_mul_squarefree z
  rw [mul_comm] at hu hv hw
  obtain ⟨hs₁,ht₁,hr₁⟩ := h.kernel_divisors hc
    (show s ∣ x from ⟨_,hu.symm⟩) (show t ∣ y from ⟨_,hv.symm⟩)
    (show r ∣ z from ⟨_,hw.symm⟩)
    (square_factor h.hx (by rw [← mul_assoc]; exact hxyz) hu.symm hss)
    (square_factor h.hy (by rw [← mul_assoc,mul_comm y x]; exact hxyz) hv.symm htt)
    (square_factor h.hz (by rw [mul_comm]; exact hxyz) hw.symm hrr)
  obtain ⟨_,_,_,_,hab,haa,hbb⟩ := hg.bounds
  obtain ⟨i,rfl⟩ := index (support hss (hs₁.trans hab))
  obtain ⟨j,rfl⟩ := index (support htt (ht₁.trans haa))
  obtain ⟨k,rfl⟩ := index (support hrr (hr₁.trans hbb))
  have hsqr : IsSquare (val i*val j*val k) := by
    have hu0 : 0 < u := by have hx := h.hx; by_contra! h0; simp [show u=0 by omega] at hu; omega
    have hv0 : 0 < v := by have h₀ := h.hy; by_contra! h0; simp [show v=0 by omega] at hv; omega
    have hw0 : 0 < w := by have h₀ := h.hz; by_contra! h0; simp [show w=0 by omega] at hw; omega
    apply cancel_square (by positivity : 0 < u*v*w)
    rw [← hu,← hv,← hw] at hxyz
    convert hxyz using 1
    ring
  rcases hg.check i j k hs₁ ht₁ hr₁ hsqr with
    h1|h2|h3
  · rw [h1.1] at hu
    rw [h1.2.1] at hv
    rw [h1.2.2] at hw
    left
    rw [one_mul] at hu hv hw
    rw [← hu,← hv,← hw]
    exact ⟨(IsSquare.sq u).mul hds,(IsSquare.sq v).mul hds,(IsSquare.sq w).mul hds⟩
  · right
    unfold Split
    rw [← hu,← hv,← hw,hl]
    refine ⟨pair_square h2.1,?_,pair_square h2.2.2⟩
    rw [show A*(A+B)*l^2*(val j*v^2)=A*(A+B)*val j*(l*v)^2 by ring]
    exact h2.2.1.mul (IsSquare.sq _)
  · exact (impossible_residues h hc hu.symm hv.symm hw.symm hl h3).elim

end FourMarks

#print axioms FourMarks.Good.check
#print axioms FourMarks.local_split
