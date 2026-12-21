import SquareClasses

/-!
# Descent on the middle square

For the eight choices (A,B) in Good, the integers v^2, u^2, w^2 cannot
have consecutive differences A*d^2, B*d^2 with v,d positive.

The fraction A*(u+w)/(u+v) is a new point. Its two possible square
classes lead to denominators u+v and u-v with the very same numerator
A*(u+w). In lowest terms that numerator is a square, hence bounded by
3*A*u. A descent leaves just u < 3*A to check.
-/

namespace FourMarks

variable {A B x y z d g u v w : ℕ}

theorem Ray.reduce (h : Ray A B x y z d) :
    ∃ a b c e g, 0 < g ∧ a.Coprime e ∧ Ray A B a b c e ∧
      x=g*a ∧ y=g*b ∧ z=g*c ∧ d=g*e := by
  let g := x.gcd d
  let a := x/g
  let e := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ h.hx
  have ha : x = g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x d)).symm
  have he : d = g*e := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x d)).symm
  have hx : g ∣ x := Nat.gcd_dvd_left _ _
  have hd : g ∣ d := Nat.gcd_dvd_right _ _
  have hy : g ∣ y := by
    rw [h.ex] at hx
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hd A)).mp hx
  have hz : g ∣ z := by rw [h.ez]; exact dvd_add hx (dvd_mul_of_dvd_right hd _)
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  refine ⟨a,b,c,e,g,hg,Nat.coprime_div_gcd_div_gcd hg,⟨?_,?_,?_,?_⟩,ha,hb,hc,he⟩
  · exact Nat.pos_of_mul_pos_left (he ▸ h.hd)
  · exact Nat.pos_of_mul_pos_left (hb ▸ h.hy)
  · apply Nat.mul_left_cancel hg
    rw [← ha,h.ex,hb,he]
    ring
  · apply Nat.mul_left_cancel hg
    rw [← hc,h.ez,ha,he]
    ring

private theorem scale_split (hs : Split x y z d) (g : ℕ) :
    Split (g*x) (g*y) (g*z) (g*d) := by
  have mult {a : ℕ} (h : IsSquare (a*d)) : IsSquare (g*a*(g*d)) := by
    rw [show g*a*(g*d)=g^2*(a*d) by ring]
    exact (IsSquare.sq _).mul h
  exact ⟨mult hs.1,mult hs.2.1,mult hs.2.2⟩

/-- Removal of the coprimality hypothesis in the local calculation. -/
theorem split_or_other (hg : Good A B) (h : Ray A B x y z d) (hs : IsSquare (x*y*z*d)) :
    Split x y z d ∨ Split (A*z) (A*(A+B)*d) ((A+B)*x) y := by
  obtain ⟨a,b,c,e,g,hp,hc,hr,rfl,rfl,rfl,rfl⟩ := h.reduce
  have hs' : IsSquare (a*b*c*e) := by
    apply cancel_square (pow_pos hp 2)
    rw [show (g^2)^2*(a*b*c*e)=g*a*(g*b)*(g*c)*(g*e) by ring]
    exact hs
  rcases local_split hg hr hc hs' with h₁|h₂
  · exact Or.inl (scale_split h₁ g)
  · right
    rw [mul_left_comm A g c,mul_left_comm (A*(A+B)) g e,mul_left_comm (A+B) g a]
    exact scale_split h₂ g

def Root (A B u : ℕ) : Prop :=
  ∃ v w d, Ray A B (u^2) (v^2) (w^2) (d^2)

/-- A split point gives a square numerator bounded by the numerator of
any positive representation of that same fraction. -/
theorem root_le (h : Ray A B x y z d) (hs : Split x y z d)
    {M D : ℕ} (hD : 0 < D) (he : x*D = M*d) : ∃ t, Root A B t ∧ t^2 ≤ M := by
  obtain ⟨a,b,c,e,g,hp,hc,hr,rfl,rfl,rfl,rfl⟩ := h.reduce
  have norm {m : ℕ} (h : IsSquare (g*m*(g*e))) : IsSquare (m*e) := by
    apply cancel_square hp
    rwa [show g^2*(m*e) = g*m*(g*e) by ring]
  have hb : b.Coprime e :=
    (Nat.coprime_add_mul_right_left ..).mp (hr.ex ▸ hc)
  have hc' : c.Coprime e := by rw [hr.ez,Nat.coprime_add_mul_right_left]; exact hc
  have sq := norm hs.1
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (coprime_square hr.hx hc sq)
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp (coprime_square hr.hy hb (norm hs.2.1))
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp (coprime_square hr.hz hc' (norm hs.2.2))
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp
    (coprime_square hr.hd hc.symm (by rw [mul_comm]; exact sq))
  refine ⟨u,⟨v,w,t,by rwa [← hu,← hv,← hw,← ht]⟩,?_⟩
  rw [← hu]
  have h₁ : a*D = M*e := by
    apply Nat.mul_left_cancel hp
    rw [← mul_assoc,he,mul_left_comm]
  have hp' : 0 < M*e := h₁ ▸ Nat.mul_pos hr.hx hD
  exact Nat.le_of_dvd (Nat.pos_of_mul_pos_right hp')
    (hc.dvd_of_dvd_mul_right (by rw [← h₁]; exact Nat.dvd_mul_right _ _))

/-- Halving only uses identities in natural numbers. -/
theorem smaller (hg : Good A B) (h : Ray A B (u^2) (v^2) (w^2) (d^2)) :
    ∃ t, Root A B t ∧ t^2 ≤ A*(u+w) := by
  obtain ⟨ha,_,hb,_⟩ := hg.bounds
  have hd := h.hd
  have hv := h.hy
  have uv : v < u := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [h.ex]
    exact Nat.lt_add_of_pos_right (by positivity)
  have uw : u < w := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [h.ez]
    exact Nat.lt_add_of_pos_right (by positivity)
  let i := u-v
  let j := w-v
  have hi : 0 < i := Nat.sub_pos_of_lt uv
  have hj : 0 < j := Nat.sub_pos_of_lt (uv.trans uw)
  have ei : v+i = u := Nat.add_sub_of_le uv.le
  have ej : v+j = w := Nat.add_sub_of_le (uv.trans uw).le
  let M := A*(u+w)
  let D := u+v
  let L := A*j
  let R := M+B*D
  have hD : 0 < D := by unfold D; omega
  have hL : 0 < L := Nat.mul_pos ha hj
  have he : M = L+A*D := by unfold M D L; rw [← ej]; ring
  have ray : Ray A B M L R D := ⟨hD,hL,he,rfl⟩
  have dif : D*i = A*d^2 := by
    have e := h.ex
    unfold D
    rw [← ei] at e ⊢
    linarith only [e]
  have key : R*i = (u+w)*L := by
    unfold R M L
    rw [add_mul,mul_assoc B,dif]
    have e := h.ez
    rw [← ej] at e ⊢
    rw [← ei] at e ⊢
    linarith only [congrArg (fun r : ℕ => A*r) e]
  have hs : IsSquare (M*L*R*D) := by
    apply cancel_square hi
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨A*(u+w)*L*d,?_⟩
    calc
      _ = M*L*(R*i)*(D*i) := by ring
      _ = _ := by rw [key,dif]; unfold M; ring
  rcases split_or_other hg ray hs with h₁|h₂
  · exact root_le ray h₁ hD rfl
  · apply root_le (ray.other ha) h₂ hi
    rw [mul_assoc,key,mul_assoc]

/-- At the end of the descent u < 3*A ≤ 24, and d ≤ u.
Only the two positive variables u,d are enumerated. -/
abbrev Small (A B : ℕ) : Prop :=
  ∀ i j : Fin 24, 0 < j.val → i.val < 3*A → A*j.val^2 < i.val^2 →
    IsSquare (i.val^2 - A*j.val^2) → ¬ IsSquare (i.val^2 + B*j.val^2)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem Good.small (hg : Good A B) : Small A B := by
  unfold Small
  rcases hg with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

theorem large (hg : Good A B) (h : Ray A B (u^2) (v^2) (w^2) (d^2)) :
    3*A ≤ u := by
  obtain ⟨ha,ha',_⟩ := hg.bounds
  have hv := h.hy
  have hd : 0 < d := by by_contra! h0; have := h.hd; simp [show d=0 by omega] at this
  have hlt : A*d^2 < u^2 := by rw [h.ex]; exact Nat.lt_add_of_pos_left hv
  have hd' : d < u := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) hlt)
  by_contra! hsmall
  have h₁ : IsSquare (u^2 - A*d^2) := by rw [h.ex,Nat.add_sub_cancel]; exact IsSquare.sq _
  have h₂ : IsSquare (u^2 + B*d^2) := by rw [← h.ez]; exact IsSquare.sq _
  exact hg.small ⟨u,by omega⟩ ⟨d,by omega⟩ hd hsmall hlt h₁ h₂

/-- Descent on the middle square. -/
theorem no_root (hg : Good A B) (u : ℕ) : ¬Root A B u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rintro ⟨v,w,d,h⟩
    obtain ⟨ha,_,_,hb,_⟩ := hg.bounds
    have hu := large hg h
    have hw : w < 2*u := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      linarith only [h.ex,h.hy,h.ez,Nat.mul_le_mul_right (d^2) hb]
    obtain ⟨t,ht,hle⟩ := smaller hg h
    apply ih t _ ht
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ A*(u+w) := hle
      _ < A*(u+2*u) := Nat.mul_lt_mul_of_pos_left (by omega) ha
      _ = 3*A*u := by ring
      _ ≤ u^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hu

/-- No positive fraction x/d > A has x(x-A*d)(x+B*d)d square. -/
theorem no_point (hg : Good A B) (h : Ray A B x y z d) : ¬IsSquare (x*y*z*d) := by
  intro hs
  rcases split_or_other hg h hs with h₁|h₂
  · obtain ⟨t,ht,_⟩ := root_le (M := x) h h₁ h.hd rfl
    exact no_root hg t ht
  · obtain ⟨t,ht,_⟩ := root_le (M := A*z) (h.other hg.bounds.1) h₂ h.hy rfl
    exact no_root hg t ht

end FourMarks

#print axioms FourMarks.split_or_other
#print axioms FourMarks.root_le
#print axioms FourMarks.smaller
#print axioms FourMarks.Good.small
#print axioms FourMarks.no_root
#print axioms FourMarks.no_point
