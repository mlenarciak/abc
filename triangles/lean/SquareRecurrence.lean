import CubicClasses

/-!
# An elementary recurrence preserving one square class

The signed formulas work on x² = y² + z². For every A coprime to
3 the multiplier on y is divisible by 3 exactly once. The multiplier
on z is a unit at 3. Primitive reduction therefore retains this gain.
-/

namespace TriangleArticle.Recurrence

open FreshFactor (sf)
open FourMarks (xy_coprime)

def mark (a b x y : ℕ) := a*x^2+b*y^2

section Signed
variable (a b x y : ℤ)
def f := a*x^2 + b*y^2
def d := a*x^4 + b*y^4
def p := (d a b x y)^2 + 4*b*y^4*f a b x y*(x^2-y^2)
def q := (d a b x y)^2 - 4*a*x^4*f a b x y*(x^2-y^2)
def r := (d a b x y)^2 - 4*x^2*y^2*(f a b x y)^2
def t := (d a b x y)^2 + 4*a*b*x^2*y^2*(x^2-y^2)^2

theorem identities :
    (x*p a b x y)^2 - (y*q a b x y)^2 = (x^2-y^2)*(r a b x y)^2 ∧
    f a b (x*p a b x y) (y*q a b x y) = f a b x y*(t a b x y)^2 := by
  unfold p q r t d f
  constructor <;> ring

end Signed

variable {a b x y z u v w j : ℕ}

private theorem natAbs_dvd_iff (m : ℕ) (u : ℤ) :
    m ∣ u.natAbs ↔ (m:ℤ) ∣ u := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

/-- At the prime 3, q has valuation exactly one and r is a unit. -/
theorem local_step (ha : ¬3 ∣ a) (hx : ¬3 ∣ x) (hy : 3 ∣ y) (b : ℕ) :
    3 ∣ (q a b x y).natAbs ∧ ¬9 ∣ (q a b x y).natAbs ∧
      ¬3 ∣ (r a b x y).natAbs := by
  have hn : ¬ 3 ∣ a*x^4 := fun h =>
    (Nat.prime_three.dvd_mul.mp h).elim ha (fun h' => hx (Nat.prime_three.dvd_of_dvd_pow h'))
  have hn' : ¬ 3 ∣ (a:ℤ)*(x:ℤ)^4 := by exact_mod_cast hn
  have h9 : (9:ℤ) ∣ (y:ℤ)^2 := by
    exact_mod_cast (show 9 ∣ y^2 from by rw [sq]; exact Nat.mul_dvd_mul hy hy)
  have he : (9:ℤ) ∣ q a b x y + 3*((a:ℤ)*x^4)^2 := by
    apply dvd_trans h9
    refine ⟨4*(a:ℤ)^2*x^6 - 4*a*b*(x:ℤ)^6 + 6*a*b*x^4*(y:ℤ)^2 +
      (b:ℤ)^2*y^6,?_⟩
    unfold q d f
    ring
  have he' : (3:ℤ) ∣ r a b x y - ((a:ℤ)*x^4)^2 := by
    apply dvd_trans ((show (3:ℤ) ∣ y by exact_mod_cast hy))
    refine ⟨2*(a:ℤ)*b*x^4*(y:ℤ)^3 + (b:ℤ)^2*y^7 -
      4*(x:ℤ)^2*y*(f a b x y)^2,?_⟩
    unfold r d
    ring
  have h3 : ¬ (3:ℤ) ∣ ((a:ℤ)*x^4)^2 :=
    fun h => hn' ((by decide : Prime (3:ℤ)).dvd_of_dvd_pow h)
  simp only [natAbs_dvd_iff]
  norm_num only [Nat.cast_ofNat]
  refine ⟨?_,?_,?_⟩
  · have := dvd_trans (show (3:ℤ) ∣ 9 by decide) he
    exact (dvd_add_left (dvd_mul_right _ _)).mp this
  · intro h
    have H := (dvd_add_right h).mp he
    rw [show (9:ℤ) = 3*3 by decide] at H
    exact h3 ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp H)
  · intro h
    exact h3 ((dvd_sub_right h).mp he')

/-- Primitive reduction. The gcd removed from all three entries is prime to 3. -/
theorem normalize (hy : 0 < y) (hz : 0 < z) (he : y^2+z^2=x^2)
    (hy3 : 3 ∣ y) (hz3 : ¬3 ∣ z) :
    ∃ u v w l : ℕ, Family u v w ∧ 0 < l ∧ ¬3 ∣ l ∧
      l*u=x ∧ l*v=y ∧ l*w=z := by
  let l := y.gcd z
  have hl : 0 < l := Nat.gcd_pos_of_pos_left _ hy
  have dy : l ∣ y := Nat.gcd_dvd_left y z
  have dz : l ∣ z := Nat.gcd_dvd_right y z
  have dx : l ∣ x := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← he]
    exact dvd_add ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr dy)
      ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr dz)
  have he₁ := Nat.mul_div_cancel' dx
  have he₂ := Nat.mul_div_cancel' dy
  have he₃ := Nat.mul_div_cancel' dz
  have nl : ¬3 ∣ l := fun h => hz3 (h.trans dz)
  refine ⟨x/l,y/l,z/l,l,?_,hl,nl,he₁,he₂,he₃⟩
  refine ⟨Nat.div_pos (Nat.le_of_dvd hy dy) hl, Nat.div_pos (Nat.le_of_dvd hz dz) hl,
    Nat.coprime_div_gcd_div_gcd hl,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < l^2 by positivity)
    rw [mul_add,← mul_pow,← mul_pow,← mul_pow,he₁,he₂,he₃,he]
  · apply (Nat.prime_three.coprime_iff_not_dvd.mpr nl).dvd_of_dvd_mul_left
    rwa [he₂]

theorem sf_scale {m k : ℕ} (h : 0 < k^2*m) : sf (k^2*m) = sf m := by
  obtain ⟨w,hw,hs⟩ := TriangleKernel.representation m
  exact FreshFactor.kernel_of_repr (z := k*w) h hs (by rw [mul_pow,mul_assoc,hw])

private theorem gain {v l h : ℕ} (hl : ¬3 ∣ l) (e : l*v=y*h)
    (hd : 3 ∣ h) (hne : ¬9 ∣ h) (j : ℕ) :
    3^(j+1) ∣ v ↔ 3^j ∣ y := by
  obtain ⟨c,hc⟩ := hd
  have hn : ¬3 ∣ c := by
    intro ht
    apply hne
    rw [hc]
    exact Nat.mul_dvd_mul (dvd_refl 3) ht
  have hel : 3^(j+1) ∣ l*v ↔ 3^(j+1) ∣ v :=
    ⟨((Nat.prime_three.coprime_iff_not_dvd.mpr hl).pow_left _).dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h _⟩
  rw [← hel,e,hc,pow_succ',mul_left_comm y 3,Nat.mul_dvd_mul_iff_left (by decide)]
  exact ⟨((Nat.prime_three.coprime_iff_not_dvd.mpr hn).pow_left _).dvd_of_dvd_mul_right,
    fun h => dvd_mul_of_dvd_left h _⟩

private theorem abs_cast (m : ℕ) (u : ℤ) :
    ((↑(m*u.natAbs):ℤ))^2 = (m*u)^2 := by
  rw [Nat.cast_mul,mul_pow,Int.natAbs_sq,mul_pow]

/-- Increasing the depth at 3 while keeping a specified square class. -/
theorem step (seed : Family x y z) (ha : ¬3 ∣ a) (b : ℕ) :
    ∃ u v w : ℕ, Family u v w ∧ sf (mark a b u v) = sf (mark a b x y) ∧
      ∀ j : ℕ, 3^(j+1) ∣ v ↔ 3^j ∣ y := by
  have hx : ¬3 ∣ x :=
    fun h => Nat.not_coprime_of_dvd_of_dvd Nat.prime_three.one_lt h seed.three (xy_coprime seed)
  have hz : ¬3 ∣ z :=
    fun h => Nat.not_coprime_of_dvd_of_dvd Nat.prime_three.one_lt seed.three h seed.cop
  obtain ⟨hq,hq',hr⟩ := local_step ha hx seed.three b
  let X := x*(p a b x y).natAbs
  let Y := y*(q a b x y).natAbs
  let Z := z*(r a b x y).natAbs
  let T := (t a b x y).natAbs
  have hY : 0 < Y := Nat.mul_pos seed.hy (Nat.pos_of_ne_zero
    (fun h => hq' (h ▸ dvd_zero 9)))
  have hy : 3 ∣ Y := dvd_mul_of_dvd_left seed.three _
  have hn : ¬3 ∣ Z := fun h => (Nat.prime_three.dvd_mul.mp h).elim hz hr
  have hZ : 0 < Z := Nat.pos_of_ne_zero (fun h => hn (h ▸ dvd_zero 3))
  obtain ⟨hs,hm⟩ := identities a b x y
  have he : Y^2+Z^2=X^2 := by
    have hh : (x:ℤ)^2-y^2=(z:ℤ)^2 := by
      have hh : (y:ℤ)^2+z^2=(x:ℤ)^2 := by exact_mod_cast seed.eq
      linarith
    rw [hh,← mul_pow] at hs
    apply Int.ofNat_inj.mp
    unfold X Y Z
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,abs_cast,abs_cast,abs_cast]
    linarith only [hs]
  have hmark : mark a b X Y = T^2 * mark a b x y := by
    apply Int.ofNat_inj.mp
    unfold mark X Y T
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq,mul_pow]
    unfold f at hm
    simp only [mul_pow] at hm
    exact hm.trans (mul_comm _ _)
  obtain ⟨u,v,w,l,hu,hl,nl,eu,ev,_⟩ := normalize hY hZ he hy hn
  refine ⟨u,v,w,hu,?_,gain nl ev hq hq'⟩
  have hu' := hu.pos
  have ha' : 0 < a := Nat.pos_of_ne_zero (fun h => ha (h ▸ dvd_zero 3))
  have hs : l^2*mark a b u v = T^2*mark a b x y := by
    rw [← hmark,← eu,← ev]
    unfold mark
    ring
  have hp : 0 < l^2*mark a b u v := by unfold mark; positivity
  rw [← sf_scale hp,hs,sf_scale (hs ▸ hp)]

/-- Every squarefree part that occurs recurs at all larger 3-adic depths. -/
theorem iterate (seed : Family x y z) (ha : ¬3 ∣ a) (b n : ℕ) :
    ∃ u v w : ℕ, Family u v w ∧ sf (mark a b u v) = sf (mark a b x y) ∧
      ∀ j : ℕ, 3^(j+n) ∣ v ↔ 3^j ∣ y := by
  induction n with
  | zero => exact ⟨x,y,z,seed,rfl,fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨u,v,w,hu,hs,h⟩ := ih
    obtain ⟨u',v',w',hu',hs',h'⟩ := step hu ha b
    exact ⟨u',v',w',hu',hs'.trans hs,fun j => (h' (j+n)).trans (h j)⟩

open UniqueFactorizationMonoid

/-- On each such sequence, rad(M)² ≤ M sf(M_initial) and M is unbounded. -/
theorem ceiling (seed : Family x y z) (ha : ¬3 ∣ a) (b n : ℕ) :
    ∃ u v w : ℕ, Family u v w ∧ 3^(n+1) ∣ v ∧
      sf (mark a b u v) = sf (mark a b x y) ∧ n < mark a b u v ∧
      radical (mark a b u v) ^ 2 ≤ mark a b u v * sf (mark a b x y) := by
  obtain ⟨u,v,w,hu,hs,h⟩ := iterate seed ha b n
  have hd : 3^(n+1) ∣ v := by
    rw [add_comm]
    exact (h 1).mpr (by simpa only [pow_one] using seed.three)
  have h₁ : n < v := lt_of_lt_of_le
    (lt_of_lt_of_le (Nat.lt_two_pow_self (n := n))
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))) (Nat.le_of_dvd hu.hy hd)
  have h₂ : v ≤ u^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) v).trans hu.lt.le
  have ha' : 0 < a := Nat.pos_of_ne_zero (fun he => ha (he ▸ dvd_zero 3))
  have hm : n < mark a b u v := lt_of_lt_of_le h₁
    (h₂.trans ((Nat.le_mul_of_pos_left _ ha').trans (Nat.le_add_right ..)))
  refine ⟨u,v,w,hu,hd,hs,hm,?_⟩
  rw [← hs]
  exact TriangleKernel.square_bound (by omega)

private theorem even_of_value (hu : Family u v w) {a b d : ℕ}
    (ht : (a=1 ∧ b=1 ∧ d=313) ∨ (a=2 ∧ b=1 ∧ d=482) ∨ (a=1 ∧ b=2 ∧ d=457))
    (hs : sf (mark a b u v) = d) : v%2 = 0 := by
  obtain ⟨m,hm,_⟩ := TriangleKernel.representation (mark a b u v)
  rw [hs] at hm
  rcases FourMarks.residues hu with h|h
  · have hm' : m^2%8=0 ∨ m^2%8=1 ∨ m^2%8=4 := by
      have aux : ∀ i : Fin 8, i.val^2%8=0 ∨ i.val^2%8=1 ∨ i.val^2%8=4 := by decide
      rw [Nat.pow_mod]
      exact aux ⟨m%8,Nat.mod_lt _ (by decide)⟩
    rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp only [mark,one_mul] at hm <;> omega
  · exact h.1

/-- The three sequences through (13,12,5) stay in the even family. -/
theorem three_sequences {d : ℕ}
    (ht : (a=1 ∧ b=1 ∧ d=313) ∨ (a=2 ∧ b=1 ∧ d=482) ∨ (a=1 ∧ b=2 ∧ d=457))
    (n : ℕ) :
    ∃ u v w : ℕ, Family u v w ∧ v%2 = 0 ∧ 3^(n+1) ∣ v ∧ ¬3^(n+2) ∣ v ∧
      sf (mark a b u v) = d ∧ radical (mark a b u v)^2 ≤ mark a b u v * d := by
  have seed : Family 13 12 5 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ha : ¬3 ∣ a := by omega
  have hk : sf (mark a b 13 12) = d := by
    rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      exact FreshFactor.kernel_of_repr (z := 1) (by decide) (by decide +kernel) (by decide)
  obtain ⟨u,v,w,hu,hs,h⟩ := iterate seed ha b n
  have hs' := hs.trans hk
  have hm : 0 < mark a b u v := by
    have hu' := hu.pos
    have ha' : 0 < a := by omega
    unfold mark
    positivity
  refine ⟨u,v,w,hu,even_of_value hu ht hs',?_,?_,hs',?_⟩
  · rw [add_comm]
    exact (h 1).mpr (by decide)
  · rw [add_comm]
    exact fun hh => (by decide : ¬3^2 ∣ 12) ((h 2).mp hh)
  · rw [← hs']
    exact TriangleKernel.square_bound hm

end TriangleArticle.Recurrence

#print axioms TriangleArticle.Recurrence.identities
#print axioms TriangleArticle.Recurrence.local_step
#print axioms TriangleArticle.Recurrence.normalize
#print axioms TriangleArticle.Recurrence.sf_scale
#print axioms TriangleArticle.Recurrence.step
#print axioms TriangleArticle.Recurrence.iterate
#print axioms TriangleArticle.Recurrence.ceiling
#print axioms TriangleArticle.Recurrence.three_sequences
