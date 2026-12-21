import CubicClasses
import PrescribedTransfer

/-!
# Square classes of the factors introduced by tripling the exponent

The extra factor (a⁶+b⁶)/(a²+b²) is a⁴-a²b²+b⁴.
The same (1,3) descent that excludes two of the four-element
products shows directly that this factor cannot be a square.
-/

namespace TriangleArticle.Prescribed

open FourMarks
variable {X Y Z r s x y z k a b p m : ℕ}

def quartic (a b : ℕ) := (a^2-b^2)*a^2+b^4

/-- An elementary obstruction on the entire positive cone. -/
theorem quartic_nonsquare (hb : 0 < b) (ha : b < a) : ¬IsSquare (quartic a b) := by
  let d := a^2-b^2
  have hh := Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0)
  have he : a^2 = d+b^2 := by unfold d; omega
  have hd : 0 < d := by omega
  rintro ⟨q,hq⟩
  have hq' : q^2=d*a^2+b^4 := (pow_two _).trans hq.symm
  have ht : b^2 < q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [hq',← pow_mul]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hd (pow_pos (hb.trans ha) _))
  let t := 2*q+2*d+b^2
  let y := 2*q+2*d
  let z := t+3*b^2
  have ray : Ray 1 3 t y z (b^2) := ⟨by positivity,by unfold y; positivity,
    by unfold t y; ring,rfl⟩
  have hne : t ≠ 3*b^2 := by unfold t; omega
  have hprod : y*z=4*a^2*t := by
    unfold z t y
    rw [he] at hq' ⊢
    linarith only [hq']
  apply one_three ray hne
  rw [mul_assoc t y z,hprod,show t*(4*a^2*t)*b^2=(2*a*t*b)^2 by ring]
  exact IsSquare.sq _

def mainPart (r s k : ℕ) := (r^(4*k)+s^(4*k))/2
def extra (r s k : ℕ) := quartic (r^(2*k)) (s^(2*k))

theorem Image.main (g : Image k r s x y z) :
    x^2+y^2=mainPart r s k ∧ 2*mainPart r s k=r^(4*k)+s^(4*k) := by
  have he : r^(4*k)+s^(4*k) = 2*(x^2+y^2) := by
    rw [show r^(4*k)=(r^(2*k))^2 by ring,show s^(4*k)=(s^(2*k))^2 by ring,← g.add,g.sub]
    ring
  unfold mainPart
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨rfl,rfl⟩

theorem Pair.main (h : Pair r s) (hk : 0 < k) :
    0 < mainPart r s k ∧ mainPart r s k%24=1 ∧ ¬IsSquare (mainPart r s k) ∧
    2*mainPart r s k=r^(4*k)+s^(4*k) := by
  obtain ⟨x,y,z,g⟩ := h.image hk
  have hx := g.fam.pos
  have ht := residues g.fam
  have hy := g.even
  refine ⟨?_,?_,?_,g.main.2⟩ <;> rw [← g.main.1]
  · positivity
  · omega
  · exact (nonsquares g.fam).1

theorem Pair.new_piece (h : Pair r s) (hk : 0 < k) :
    0 < extra r s k ∧ ¬IsSquare (extra r s k) := by
  have hs := h.pos
  exact ⟨by unfold extra quartic; positivity,
    quartic_nonsquare (pow_pos hs _) (Nat.pow_lt_pow_left h.lt (by omega))⟩

theorem extra_product (h : Pair r s) (hk : 0 < k) :
    mainPart r s (k*3)=mainPart r s k * extra r s k := by
  have hu := (h.main hk).2.2.2
  have hv := (h.main (Nat.mul_pos hk (by decide : 0 < 3))).2.2.2
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [hv,← mul_assoc 2,hu]
  unfold extra quartic
  have he : r^(4*(k*3))=((r^(2*k))^2)^3 := by ring
  have hf : s^(4*(k*3))=((s^(2*k))^2)^3 := by ring
  rw [he,hf,show r^(4*k)=(r^(2*k))^2 by ring,show s^(4*k)=(s^(2*k))^2 by ring,
    show (s^(2*k))^4=((s^(2*k))^2)^2 by ring]
  have ht := Nat.pow_le_pow_left (Nat.pow_le_pow_left h.lt.le (2*k)) 2
  generalize (r^(2*k))^2 = A, (s^(2*k))^2 = B at *
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ht
  rw [hd,Nat.add_sub_cancel_left]
  ring

/-- A prime of the old part cannot divide either input. -/
theorem units (h : Pair r s) (hk : 0 < k) (hp : p.Prime) (hd : p ∣ mainPart r s k) :
    ¬p ∣ r ∧ ¬p ∣ s := by
  have t := dvd_mul_of_dvd_right hd 2
  rw [(h.main hk).2.2.2] at t
  have hn : 4*k ≠ 0 := by omega
  constructor
  · intro a
    have b := (Nat.dvd_add_iff_right (dvd_pow a hn)).mpr t
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt a (hp.dvd_of_dvd_pow b) h.cop
  · intro b
    have a := (Nat.dvd_add_iff_left (dvd_pow b hn)).mpr t
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow a) b h.cop

theorem large_three (h : Pair r s) (hk : 0 < k) (hp : p.Prime)
    (hd : p ∣ mainPart r s k) : 3 < p := by
  have he := (h.main hk).2.1
  have hl := hp.two_le
  by_contra! hle
  interval_cases p <;> omega

theorem extra_coprime (h : Pair r s) (hk : 0 < k) :
    (mainPart r s k).Coprime (extra r s k) := by
  apply Nat.coprime_of_dvd
  intro p hp hd ht
  have hh := large_three h hk hp hd
  have hu := (units h hk hp hd).2
  have he : extra r s k + 3*r^(4*k)*s^(4*k) = (2*mainPart r s k)^2 := by
    rw [(h.main hk).2.2.2]
    unfold extra quartic
    rw [show (r^(2*k))^2=r^(4*k) by ring,show (s^(2*k))^2=s^(4*k) by ring,
      show (s^(2*k))^4=(s^(4*k))^2 by ring]
    have hle := Nat.pow_le_pow_left h.lt.le (4*k)
    obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le hle
    rw [he,Nat.add_sub_cancel_left]
    ring
  have hh' : p ∣ 3*r^(4*k)*s^(4*k) := by
    apply (Nat.dvd_add_iff_right ht).mpr
    rw [he]; exact dvd_pow (dvd_mul_of_dvd_right hd _) (by decide)
  rcases hp.dvd_mul.mp hh' with hpr|hps
  · rcases hp.dvd_mul.mp hpr with h3|hr
    · exact (not_le_of_gt hh) (Nat.le_of_dvd (by decide) h3)
    · exact (units h hk hp hd).1 (hp.dvd_of_dvd_pow hr)
  · exact hu (hp.dvd_of_dvd_pow hps)

def Witness (p m : ℕ) : Prop := p.Prime ∧ p ∣ m ∧ Odd (m.factorization p)

theorem odd_prime (hm : 0 < m) (hs : ¬IsSquare m) : ∃ p, Witness p m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (sf_nontrivial hs)
  have he : FreshFactor.sf m ≠ 0 := by
    intro ht
    have hh := TriangleKernel.decompose m
    rw [ht,mul_zero] at hh
    omega
  have hh := hp.factorization_pos_of_dvd he hd
  have ht := TriangleKernel.parity hm p
  exact ⟨p,hp,hd.trans (sf_dvd _),Nat.odd_iff.mpr (by omega)⟩

theorem Witness.multiply (w : Witness p a) (hc : a.Coprime b) (hb : 0 < b) :
    Witness p (a*b) := by
  obtain ⟨hp,hd,ho⟩ := w
  have ha : a ≠ 0 := by
    intro he; rw [he] at ho; simp at ho
  have hn : ¬p ∣ b := fun he => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd he hc
  refine ⟨hp,dvd_mul_of_dvd_left hd _,?_⟩
  rwa [Nat.factorization_mul ha hb.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
    add_zero]

end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.quartic_nonsquare
#print axioms TriangleArticle.Prescribed.extra_product
#print axioms TriangleArticle.Prescribed.extra_coprime
#print axioms TriangleArticle.Prescribed.odd_prime
