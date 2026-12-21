import TriangleComparisons
import TriangleSupport

/-!
# Taking even powers of the sum and difference of the legs

For r = Y + Z, s = |Y - Z| we have r⁴ - s⁴ = 8X²YZ.
Its radical is precisely that of XYZ. This permits the same
construction for either choice of the even leg.
-/

namespace TriangleArticle.Prescribed

open UniqueFactorizationMonoid
open EisensteinPower (radmono radmul)

variable {X Y Z r s x y z k a b : ℕ}

structure Pair (r s : ℕ) : Prop where
  pos : 0 < s
  lt : s < r
  cop : r.Coprime s
  rodd : Odd r
  sodd : Odd s
  r3 : ¬ 3 ∣ r
  s3 : ¬ 3 ∣ s

structure Image (k r s x y z : ℕ) : Prop where
  fam : Family x y z
  add : x+y = r^(2*k)
  sub : x = y+s^(2*k)
  leg : z = (r*s)^k
  even : 2 ∣ y

structure Legs (X Y Z r s : ℕ)  : Prop extends Pair r s where
  sum : r = Y+Z
  squares : r^2+s^2 = 2*X^2
  diff : r^2 = s^2+4*Y*Z

private theorem parity (f : Family X Y Z) : Odd (Y+Z) := by
  have hn : ¬2 ∣ X := by
    intro he
    have h4 : 4 ∣ Y^2+Z^2 := by rw [f.eq,pow_two]; exact Nat.mul_dvd_mul he he
    have aux : ∀ i j : ZMod 4, i^2+j^2=0 → 2*i=0 ∧ 2*j=0 := by decide
    have h := (ZMod.natCast_eq_zero_iff ..).mpr h4
    push_cast at h
    obtain ⟨hi,hj⟩ := aux _ _ h
    have hy : 4 ∣ 2*Y := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hi)
    have hz : 4 ∣ 2*Z := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hj)
    exact Nat.not_coprime_of_dvd_of_dvd Nat.prime_two.one_lt
      (by omega : 2 ∣ Y) (by omega : 2 ∣ Z) f.cop
  have h : ¬2 ∣ (Y+Z)^2 := by
    intro he
    have hs : (Y+Z)^2 = X^2+2*(Y*Z) := by rw [← f.eq]; ring
    rw [hs] at he
    exact hn (Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_mul_right ..)).mpr he))
  exact Nat.odd_iff.mpr (by
    have hn' : ¬2 ∣ Y+Z := fun hv => h (dvd_pow hv (by decide : 2 ≠ 0))
    omega)

private theorem odd_coprime (ha : Odd (a+b)) (hc : a.Coprime b) (h : a = b+s) :
    (a+b).Coprime s := by
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  have he := Nat.dvd_sub h₁ h₂
  rw [show a+b-s=2*b by omega] at he
  have hpb : p ∣ b := (hp.dvd_mul.mp he).resolve_left (fun ht =>
    hp.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr ha) ht h₁))
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((Nat.dvd_add_iff_left hpb).mpr h₁) hpb hc

theorem legs (f : Family X Y Z) : ∃ r s, Legs X Y Z r s := by
  have he := parity f
  have hh := Nat.odd_iff.mp he
  have hy := f.hy
  have hz := f.hz
  have h3 := f.three
  have hZ : ¬3 ∣ Z := fun hd =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h3 hd f.cop
  have hd : ¬3 ∣ Y+Z := by omega
  rcases le_total Z Y with h|h
  · obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le h
    refine ⟨Y+Z,s,⟨⟨by omega,by omega,odd_coprime he f.cop e,he,
      Nat.odd_iff.mpr (by omega),hd,by omega⟩,rfl,?_,?_⟩⟩
    · rw [← f.eq,e]; ring
    · rw [e]; ring
  · obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le h
    have hco := odd_coprime ((Nat.add_comm ..) ▸ he : Odd (Z+Y)) f.cop.symm e
    rw [Nat.add_comm Z Y] at hco
    refine ⟨Y+Z,s,⟨⟨by omega,by omega,hco,he,
      Nat.odd_iff.mpr (by omega),hd,by omega⟩,rfl,?_,?_⟩⟩
    · rw [← f.eq,e]; ring
    · rw [e]; ring

private theorem image_coprime (hc : r.Coprime s) (hk : 0 < k)
    (e₁ : x+y = r^(2*k)) (e₂ : x = y+s^(2*k)) : y.Coprime ((r*s)^k) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hz
  have hr : p ∣ r^(2*k) ↔ p ∣ x := by rw [← e₁]; exact (Nat.dvd_add_iff_left hd).symm
  have hs : p ∣ x ↔ p ∣ s^(2*k) := by rw [e₂]; exact (Nat.dvd_add_iff_right hd).symm
  have hh : p ∣ r ∨ p ∣ s := hp.dvd_mul.mp (hp.dvd_of_dvd_pow hz)
  rcases hh with h|h
  · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt h
      (hp.dvd_of_dvd_pow ((hr.trans hs).mp (dvd_pow h (by omega : 2*k ≠ 0)))) hc
  · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      (hp.dvd_of_dvd_pow ((hr.trans hs).mpr (dvd_pow h (by omega : 2*k ≠ 0)))) h hc

private theorem unit_square (ha : ¬3 ∣ a) : a^2 ≡ 1 [MOD 3] := by
  have hv : a ≡ 1 [MOD 3] ∨ a ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
  rcases hv with h|h <;> exact (h.pow 2).trans (by decide)

theorem Pair.image (p : Pair r s) (hk : 0 < k) : ∃ x y z, Image k r s x y z := by
  have hl := Nat.pow_lt_pow_left p.lt (by omega : 2*k ≠ 0)
  have he := Nat.odd_iff.mp (p.rodd.pow (n:=2*k))
  have hs := Nat.odd_iff.mp (p.sodd.pow (n:=2*k))
  let y := (r^(2*k)-s^(2*k))/2
  let x := y+s^(2*k)
  have h₁ : x+y = r^(2*k) := by unfold x y; omega
  have h₂ : x = y+s^(2*k) := rfl
  have hm : r^(2*k) ≡ s^(2*k) [MOD 3] := by
    rw [pow_mul,pow_mul]
    exact ((unit_square p.r3).pow k).trans ((unit_square p.s3).pow k).symm
  have h4 : r^(2*k) ≡ s^(2*k) [MOD 4] := by
    have haux {t : ℕ} (ht : Odd t) : t^2 ≡ 1 [MOD 4] := by
      have hh := Nat.odd_iff.mp ht
      have hv : t ≡ 1 [MOD 4] ∨ t ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
      rcases hv with h|h <;> exact (h.pow 2).trans (by decide)
    rw [pow_mul,pow_mul]
    exact ((haux p.rodd).pow k).trans ((haux p.sodd).pow k).symm
  unfold Nat.ModEq at hm h4
  have hy : 0 < y := by unfold y; omega
  have hp := p.pos
  have hr := p.lt
  refine ⟨x,y,(r*s)^k,⟨⟨hy,pow_pos (Nat.mul_pos (by omega) hp) _,image_coprime p.cop hk h₁ h₂,
    ?_,by omega⟩,h₁,h₂,rfl,by omega⟩⟩
  have hu : ((r*s)^k)^2 = (x+y)*s^(2*k) := by
    rw [h₁,← mul_pow,← pow_mul,Nat.mul_comm k]
  rw [hu,h₂]
  ring

theorem Legs.divides (l : Legs X Y Z r s) (g : Image k r s x y z) : 2*Y*Z ∣ y := by
  have h := geom_sum₂_mul_of_ge (Nat.pow_le_pow_left l.lt.le 2) k
  rw [← pow_mul,← pow_mul,l.diff,Nat.add_sub_cancel_left] at h
  have e : r^(2*k)-s^(2*k) = 2*y := by have := g.add; have := g.sub; omega
  rw [e] at h
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
  rw [← h,show 2*(2*Y*Z)=4*Y*Z by ring]
  exact dvd_mul_left _ _

end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.legs
#print axioms TriangleArticle.Prescribed.Pair.image
#print axioms TriangleArticle.Prescribed.Legs.divides
