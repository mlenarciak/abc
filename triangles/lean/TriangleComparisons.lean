import TriangleArticle
import PowerForward

/-!
# Pointwise comparisons

This file checks the integer inequalities in (3.3) and (3.4), with denominators
cleared. In (3.3) we order the two adjacent sides so the square root of the
discriminant is nonnegative. The argument is symmetric in the two sides.
-/

namespace TriangleArticle

open UniqueFactorizationMonoid
open TriangleForward (Q G Z)
open TriangleKernel (F)

open EisensteinPower (even_product radmono radmul)

/-- Only the factor 4 needs to be removed from the discriminant identity. -/
theorem primitive_sum {a b k : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (cop : a.Coprime b) (e : Q a b = k^2) :
    ∃ g j : ℕ, G a b = 2*g ∧ Z a b = 2*j ∧
      0 < g ∧ 0 < j ∧ 27*g^2 + j^2 = k^6 ∧ (27*g^2).Coprime (j^2) := by
  simpa only [← pow_mul] using EisensteinPower.primitive_sum (by decide : 2 ≤ 2) ha hab cop e

/-- Equation (3.3), including the exact primitive sum and both height comparisons. -/
theorem forward {a b k : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (cop : a.Coprime b) (e : Q a b = k^2) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ m+n = k^6 ∧
      (a+b)^2 * radical (m*n*k^6) ≤ 4*k^6 * radical (G a b) ∧
      k^6 ≤ ((a+b)^2)^3 := by
  have hb := lt_of_lt_of_le ha hab
  obtain ⟨m,n,hm,hn,hc,hs,hr,ht⟩ :=
    EisensteinPower.forward (by decide : 2 ≤ 2) ha hb cop e
  have hk : k ≤ a+b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← e]
    unfold Q
    nlinarith
  rw [← pow_mul] at hs hr ht
  refine ⟨m,n,hm,hn,hc,hs,?_,by rw [← pow_mul (a+b)]; exact ht⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a+b by omega)
  calc
    _ = (a+b)^3 * radical (m*n*k^6) := by ring
    _ ≤ 4*k^6*k * radical (G a b) := hr
    _ ≤ 4*k^6*(a+b) * radical (G a b) := by gcongr
    _ = _ := by ring

private theorem euclid {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (cop : r.Coprime s) (h : r+s=c) (odd : s % 2 = 1) :
    ∃ x y z, Family x y z ∧ x = c^2+r^2 ∧ x*y*z = (2 * (r*s*c)) * (x*(c+r)) := by
  let l := s*(c+r)
  let m := 2*c*r
  let x := c^2+r^2
  have hc : 0 < c := by omega
  have hcr : c.Coprime r := h ▸ Nat.coprime_self_add_left.mpr cop.symm
  have hl : (l:ℤ) = (c:ℤ)^2 - (r:ℤ)^2 := by unfold l; rw [← h]; push_cast; ring
  have hm : (m:ℤ) = 2*c*r := by simp [m]
  have hx : (x:ℤ) = (c:ℤ)^2 + (r:ℤ)^2 := by simp [x]
  have he : ((c:ℤ)%2 = 0 ∧ (r:ℤ)%2 = 1) ∨ ((c:ℤ)%2 = 1 ∧ (r:ℤ)%2 = 0) := by omega
  have hp := (@PythagoreanTriple.coprime_classification (l:ℤ) (m:ℤ) (x:ℤ)).mpr
    ⟨(c:ℤ), (r:ℤ), Or.inl ⟨hl,hm⟩, Or.inl hx, hcr, he⟩
  have hlm : l.Coprime m := hp.2
  have heq : l^2 + m^2 = x^2 := by
    simp only [pow_two]
    exact_mod_cast hp.1.eq
  have hl0 : 0 < l := by unfold l; positivity
  have hm0 : 0 < m := by unfold m; positivity
  rcases orientation heq with h3 | h3
  · exact ⟨x,l,m,⟨hl0,hm0,hlm,heq,h3⟩,rfl,by unfold l m; ring⟩
  · exact ⟨x,m,l,⟨hm0,hl0,hlm.symm,(Nat.add_comm ..).trans heq,h3⟩,rfl,
      by unfold l m; ring⟩

private theorem ordered {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (cop : r.Coprime s) (h : r+s=c) (odd : s % 2 = 1) :
    ∃ x y z, Family x y z ∧
      c * R x y z < 2*x^2 * radical (r*s*c) ∧
      2*x^2 * (R x y z * F (x^2) (y^2)) < 4 * (H x y)^2 * R x y z ∧
      c^8 ≤ H x y ∧ H x y ≤ 48*c^8 ∧ c^2 ≤ x ∧ x ≤ 2*c^2 := by
  obtain ⟨x,y,z,f,hx,hxyz⟩ := euclid hr hs cop h odd
  have hc : 0 < c := by omega
  have xp := f.pos
  have hlo : c^2 ≤ x := by rw [hx]; omega
  have hhi : x ≤ 2*c^2 := by
    have := Nat.pow_le_pow_left (by omega : r ≤ c) 2
    omega
  have hR : R x y z ≤ radical (r*s*c) * (x*(c+r)) := by
    have h2 : 2 ∣ r*s*c := by rw [← h]; exact even_product r s
    have d : 2*(r*s*c) ∣ (r*s*c)^2 := by
      rw [pow_two]
      exact Nat.mul_dvd_mul h2 dvd_rfl
    have hrad := radmono d (by positivity)
    rw [radical_pow _ (by decide : 2 ≠ 0)] at hrad
    unfold R
    rw [hxyz]
    exact (radmul _ _).trans <| Nat.mul_le_mul hrad (Nat.radical_le_self_iff.mpr (by positivity))
  refine ⟨x,y,z,f,?_,?_,?_,?_,hlo,hhi⟩
  · calc
      _ ≤ c * (radical (r*s*c) * (x*(c+r))) := Nat.mul_le_mul_left c hR
      _ < c * (radical (r*s*c) * (x*(2*c))) := by gcongr; omega
      _ = 2*c^2*x*radical (r*s*c) := by ring
      _ ≤ 2*x*x*radical (r*s*c) := by gcongr
      _ = 2*x^2*radical (r*s*c) := by ring
  · have rp : 0 < R x y z := Nat.radical_pos _
    calc
      _ = 2 * R x y z * (x^2 * F (x^2) (y^2)) := by ring
      _ < 2 * R x y z * (2 * H x y ^ 2) := Nat.mul_lt_mul_of_pos_left f.cubic (by positivity)
      _ = 4 * (H x y)^2 * R x y z := by ring
  · calc
      c^8 = (c^2)^4 := by ring
      _ ≤ x^4 := Nat.pow_le_pow_left hlo _
      _ ≤ H x y := by unfold H; nlinarith
  · have := f.lt
    calc
      H x y ≤ x^2 * (3*x^2) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*x^4 := by ring
      _ ≤ 3*(2*c^2)^4 := by gcongr
      _ = 48*c^8 := by ring

/-- Equation (3.4) for every coprime sum, including 1 + 1. -/
theorem reverse {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (h : a+b=c) :
    ∃ x y z, Family x y z ∧
      c * R x y z < 2*x^2 * radical (a*b*c) ∧
      2*x^2 * (R x y z * F (x^2) (y^2)) < 4 * (H x y)^2 * R x y z ∧
      c^8 ≤ H x y ∧ H x y ≤ 48*c^8 ∧ c^2 ≤ x ∧ x ≤ 2*c^2 := by
  by_cases odd : b % 2 = 1
  · exact ordered ha hb cop h odd
  · have ha' : a % 2 = 1 := by
      by_contra hn
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (by omega : 2 ∣ a) (by omega : 2 ∣ b) cop
    simpa only [Nat.mul_comm b a] using ordered hb ha cop.symm ((Nat.add_comm ..).trans h) ha'


end TriangleArticle

#print axioms TriangleArticle.forward
#print axioms TriangleArticle.reverse
