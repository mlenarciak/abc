import TriangleArticle
import FourMarkExclusion
import LocalSieve
import PythSupport

/-!
# Square classes of the cubic factor on the Pythagorean family

In the two parities the single factor 2 belongs respectively to the
first and second term. All three odd parts are nonsquares, including
the middle term after division by 2 when Y is even.
-/

namespace FourMarks

open TriangleArticle (Family)
open TriangleKernel (F)
open FreshFactor (sf)
variable {X Y Z u v A B C : ℕ}

theorem xy_coprime (f : Family X Y Z) : X.Coprime Y :=
  Nat.Coprime.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
    (dvd_pow_self _ (by decide : 2 ≠ 0)) f.coprime

set_option maxHeartbeats 3000000 in
private theorem small_residues :
    ∀ x y : Fin 48, x.val%3 ≠ 0 → y.val%3 = 0 →
    (x.val%2 ≠ 0 ∨ y.val%2 ≠ 0) →
    ∀ z : Fin 48, (y.val^2+z.val^2)%48 = x.val^2%48 →
    ((y.val%2=1 ∧ (x.val^2+y.val^2)%48=34 ∧
        (2*x.val^2+y.val^2)%24=11 ∧ (x.val^2+2*y.val^2)%24=19) ∨
     (y.val%2=0 ∧ (x.val^2+y.val^2)%24=1 ∧
        (2*x.val^2+y.val^2)%48=2 ∧ (x.val^2+2*y.val^2)%24=1)) := by
  decide +kernel

theorem residues (f : Family X Y Z) :
    (Y%2=1 ∧ (X^2+Y^2)%48=34 ∧ (2*X^2+Y^2)%24=11 ∧ (X^2+2*Y^2)%24=19) ∨
    (Y%2=0 ∧ (X^2+Y^2)%24=1 ∧ (2*X^2+Y^2)%48=2 ∧ (X^2+2*Y^2)%24=1) := by
  let r (a : ℕ) : Fin 48 := ⟨a%48,Nat.mod_lt _ (by decide)⟩
  have he (a : ℕ) : (r a).val ≡ a [MOD 48] := Nat.mod_mod _ _
  have hs (a : ℕ) := (he a).pow 2
  have two (a : ℕ) : (r a).val%2 = a%2 := (he a).of_dvd (by decide : 2∣48)
  have three (a : ℕ) : (r a).val%3 = a%3 := (he a).of_dvd (by decide : 3∣48)
  have hX : (r X).val%3 ≠ 0 := by
    rw [three,ne_eq,← Nat.dvd_iff_mod_eq_zero]
    exact fun h => Nat.not_coprime_of_dvd_of_dvd Nat.prime_three.one_lt h f.three (xy_coprime f)
  have hY : (r Y).val%3 = 0 := by rw [three,← Nat.dvd_iff_mod_eq_zero]; exact f.three
  have h2 : (r X).val%2 ≠ 0 ∨ (r Y).val%2 ≠ 0 := by
    rw [two,two,ne_eq,ne_eq,← Nat.dvd_iff_mod_eq_zero,← Nat.dvd_iff_mod_eq_zero]
    by_contra! h
    exact Nat.not_coprime_of_dvd_of_dvd Nat.prime_two.one_lt h.1 h.2 (xy_coprime f)
  have hh : (r Y).val^2 + (r Z).val^2 ≡ (r X).val^2 [MOD 48] := by
    apply ((hs Y).add (hs Z)).trans
    rw [f.eq]
    exact (hs X).symm
  have t := small_residues _ _ hX hY h2 _ hh
  have h₁ := (hs X).add (hs Y)
  have h₂ := ((hs X).mul_left 2).add (hs Y)
  have h₃ := (hs X).add ((hs Y).mul_left 2)
  have h₁' := h₁.of_dvd (by decide : 24∣48)
  have h₂' := h₂.of_dvd (by decide : 24∣48)
  have h₃' := h₃.of_dvd (by decide : 24∣48)
  unfold Nat.ModEq at h₁ h₂ h₁' h₂' h₃'
  rwa [two,h₁,h₂',h₃',h₁',h₂] at t

/-- All three disjoint factors have a nontrivial odd part in square classes. -/
theorem nonsquares (f : Family X Y Z) :
    ¬ IsSquare (X^2+Y^2) ∧ ¬ IsSquare (X^2+2*Y^2) ∧
    ∀ t : ℕ, 2*X^2+Y^2 = 2*t → ¬ IsSquare t := by
  have diff : X^2-Y^2 = Z^2 := by rw [← f.eq,Nat.add_sub_cancel_left]
  have hy : 0 < Y^2 := pow_pos f.hy _
  have h₁ := no_four hy f.lt {0,1,2,3} (by decide)
  have h₂ := no_four hy f.lt {0,1,3,5} (by decide)
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton] at h₁ h₂
  change ¬ IsSquare (X^2*(Y^2*((X^2+Y^2)*(X^2-Y^2)))) at h₁
  change ¬ IsSquare (X^2*(Y^2*((X^2-Y^2)*(X^2+2*Y^2)))) at h₂
  rw [diff] at h₁ h₂
  refine ⟨fun h => h₁ ((IsSquare.sq _).mul ((IsSquare.sq _).mul (h.mul (IsSquare.sq _)))),
    fun h => h₂ ((IsSquare.sq _).mul ((IsSquare.sq _).mul ((IsSquare.sq _).mul h))),
    fun t e ht => ?_⟩
  apply no_twice hy f.lt
  rw [diff,e,show 2*X^2*Y^2*Z^2*(2*t)=(2*X*Y*Z)^2*t by ring]
  exact (IsSquare.sq _).mul ht

theorem sf_squarefree (a : ℕ) : Squarefree (sf a) := by
  obtain ⟨_,_,h⟩ := TriangleKernel.representation a
  exact h

theorem sf_dvd (a : ℕ) : sf a ∣ a := by
  refine ⟨TriangleKernel.root a ^ 2,?_⟩
  rw [mul_comm]
  exact (TriangleKernel.decompose a).symm

theorem sf_nontrivial {a : ℕ} (h : ¬IsSquare a) : sf a ≠ 1 := by
  intro he
  have hd := TriangleKernel.decompose a
  rw [he,mul_one] at hd
  exact h ((isSquare_iff_exists_sq _).mpr ⟨_,hd.symm⟩)

theorem sf_residue {a : ℕ} (ho : a%2 ≠ 0) (ht : a%3 ≠ 0) : sf a % 24 = a%24 := by
  obtain ⟨w,hw,_⟩ := TriangleKernel.representation a
  have h₂ : w%2 ≠ 0 := by
    intro he
    exact ho (Nat.dvd_iff_mod_eq_zero.mp (show 2 ∣ a from by
      rw [← hw]; exact dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr he) (by decide)) _))
  have h₃ : w%3 ≠ 0 := by
    intro he
    exact ht (Nat.dvd_iff_mod_eq_zero.mp (show 3 ∣ a from by
      rw [← hw]; exact dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr he) (by decide)) _))
  have aux : ∀ i : Fin 24, i.val%2 ≠ 0 → i.val%3 ≠ 0 → i.val^2%24=1 := by decide
  have hm : w^2%24 = 1 := (Nat.pow_mod w 2 24).trans
    (aux ⟨w%24,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega))
  nth_rw 2 [← hw]
  rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod]

private theorem odd_coprime {a : ℕ} (h : a%2=1) : Nat.Coprime 2 (sf a) :=
  Nat.Coprime.of_dvd_right (sf_dvd _) (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))

theorem combined {l m : ℕ} (f : Family X Y Z)
    (ha : X^2+Y^2=l*A) (hb : 2*X^2+Y^2=m*B) (hc : X^2+2*Y^2=C) (he : l*m=2)
    (o₁ : A%2=1) (o₂ : B%2=1) (o₃ : C%2=1) :
    Classes X Y (l*sf A) (m*sf B) (sf C) ∧
      sf (F (X^2) (Y^2)) = 2*(sf A * sf B * sf C) := by
  obtain ⟨r,er,sr⟩ := TriangleKernel.representation A
  obtain ⟨s,es,ss⟩ := TriangleKernel.representation B
  obtain ⟨t,et,st⟩ := TriangleKernel.representation C
  have h₁ : l*sf A*r^2=X^2+Y^2 := by rw [ha,mul_assoc l,mul_comm (sf A),er]
  have h₂ : m*sf B*s^2=2*X^2+Y^2 := by rw [hb,mul_assoc m,mul_comm (sf B),es]
  have h₃ : sf C*t^2=X^2+2*Y^2 := by rw [mul_comm,et,hc]
  refine ⟨⟨⟨r,h₁.symm⟩,⟨s,h₂.symm⟩,⟨t,h₃.symm⟩⟩,?_⟩
  have ht := dvd_pow f.three (by decide : 2 ≠ 0)
  obtain ⟨hab,hac,hbc⟩ := PythSupport.disjoint f.coprime ht
  have da : sf A ∣ X^2+Y^2 := by rw [ha]; exact dvd_mul_of_dvd_right (sf_dvd _) _
  have db : sf B ∣ 2*X^2+Y^2 := by rw [hb]; exact dvd_mul_of_dvd_right (sf_dvd _) _
  have dc : sf C ∣ X^2+2*Y^2 := by rw [hc]; exact sf_dvd _
  have h₄ := (Nat.squarefree_mul (Nat.Coprime.of_dvd da db hab)).mpr ⟨sr,ss⟩
  have h₅ := (Nat.squarefree_mul ((Nat.Coprime.of_dvd da dc hac).mul_left
    (Nat.Coprime.of_dvd db dc hbc))).mpr ⟨h₄,st⟩
  have h₆ := ((odd_coprime o₁).mul_right (odd_coprime o₂)).mul_right (odd_coprime o₃)
  have hsf := (Nat.squarefree_mul h₆).mpr ⟨by decide +kernel,h₅⟩
  have hX := f.pos
  apply FreshFactor.kernel_of_repr (z := r*s*t) (by unfold F; positivity) hsf
  unfold F
  rw [← h₁,← h₂,← h₃,← he]
  ring

end FourMarks

#print axioms FourMarks.xy_coprime
#print axioms FourMarks.residues
#print axioms FourMarks.nonsquares
#print axioms FourMarks.sf_residue
#print axioms FourMarks.combined
