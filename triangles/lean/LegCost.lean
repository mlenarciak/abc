import LegPowers

/-!
# Radical and height costs for raising the two odd numbers

With n = 2k the loss in X² / rad(XYZ) is at most 4k.
-/

namespace TriangleArticle.Prescribed

open UniqueFactorizationMonoid
open EisensteinPower (radmono radmul)

variable {X Y Z r s x y z k a b M : ℕ}

theorem Legs.geom (l : Legs X Y Z r s) (g : Image k r s x y z) :
    ∃ C : ℕ, x*y = 2*X^2*Y*Z*C ∧ r^4*C ≤ k*(r^(2*k))^2 := by
  let C := ∑ i ∈ Finset.range k, (r^4)^i*(s^4)^(k-1-i)
  have he : C * (r^4-s^4) = (r^4)^k-(s^4)^k :=
    geom_sum₂_mul_of_ge (Nat.pow_le_pow_left l.lt.le 4) k
  have hd : r^4-s^4=8*X^2*Y*Z := by
    have hu : r^4 = s^4+8*X^2*Y*Z := calc
      _ = s^4+(4*Y*Z)*(r^2+s^2) := by
        rw [show r^4=(r^2)^2 by ring,l.diff]; ring
      _ = _ := by rw [l.squares]; ring
    omega
  have hw : (r^4)^k = (s^4)^k+4*(x*y) := by
    rw [show (r^4)^k=(r^(2*k))^2 by ring,show (s^4)^k=(s^(2*k))^2 by ring,
      ← g.add,g.sub]
    ring
  rw [hd,hw,Nat.add_sub_cancel_left] at he
  refine ⟨C,by linarith only [he],?_⟩
  unfold C
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range k, (r^4)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := Finset.mem_range.mp hi
      calc
        _ ≤ r^4*((r^4)^i*(r^4)^(k-1-i)) := by gcongr; exact l.lt.le
        _ = _ := by rw [← pow_add,← pow_succ',show i+(k-1-i)+1=k by omega]
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]; ring

theorem Legs.cost (f : Family X Y Z) (l : Legs X Y Z r s) (g : Image k r s x y z)
    (hk : 0 < k) :
    X^2 * R x y z ≤ 4*k*x^2 * R X Y Z ∧ X ≤ x ∧ x ≤ (2*X)^(2*k) := by
  have hr := l.lt
  have hs := l.pos
  have hrp : 0 < r := hs.trans hr
  have hx := f.pos
  have hy := f.hy
  have hz := f.hz
  have hu := g.add
  have hv := g.sub
  have hh : X^2 ≤ r^2 := by
    have := Nat.pow_le_pow_left hr.le 2
    have := l.squares
    omega
  have ht : r ≤ 2*X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    have := l.squares
    omega
  have hX : X ≤ r := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  have hr1 : r ≤ x := by
    have hq := Nat.pow_le_pow_right (show 0 < r by omega) (show 2 ≤ 2*k by omega)
    have hle : r = 1 ∨ 2*r ≤ r^2 := by
      rcases lt_or_ge r 2 with hh'|hh'
      · left; omega
      · right; rw [pow_two]; exact Nat.mul_le_mul_right _ hh'
    have hpos := g.fam.pos
    omega
  refine ⟨?_,hX.trans hr1, (show x ≤ r^(2*k) by omega).trans (Nat.pow_le_pow_left ht _)⟩
  obtain ⟨C,hC,hb⟩ := l.geom g
  have hcp : 0 < C := by
    have h := Nat.mul_pos g.fam.pos g.fam.hy
    rw [hC] at h
    exact Nat.pos_of_mul_pos_left h
  have hd : 2 ∣ Y*Z := by
    have h := Nat.odd_iff.mp l.rodd
    rw [l.sum] at h
    rcases (show 2 ∣ Y ∨ 2 ∣ Z by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have h₂ : 2*X^2*Y*Z ∣ (X*Y*Z)^2 := by
    obtain ⟨w,hw⟩ := hd
    refine ⟨w,?_⟩
    calc
      _ = X^2*(Y*Z)*(Y*Z) := by ring
      _ = X^2*(Y*Z)*(2*w) := by rw [hw]
      _ = _ := by ring
  have h₃ : radical (2*X^2*Y*Z) ≤ R X Y Z := by
    have h := radmono h₂ (by positivity)
    rw [radical_pow _ (by decide : 2 ≠ 0)] at h
    exact h
  have hrad : R x y z ≤ R X Y Z*C*(r*s) := by
    unfold R
    rw [hC,g.leg]
    calc
      _ ≤ radical (2*X^2*Y*Z*C) * radical ((r*s)^k) := radmul _ _
      _ ≤ radical (2*X^2*Y*Z) * radical C * radical ((r*s)^k) := by
        gcongr
        exact radmul _ _
      _ ≤ _ := by
        rw [radical_pow _ hk.ne']
        exact Nat.mul_le_mul (Nat.mul_le_mul h₃ (Nat.radical_le_self_iff.mpr hcp.ne'))
          (Nat.radical_le_self_iff.mpr (by positivity))
  calc
    _ ≤ r^2 * (R X Y Z*C*(r*r)) := by
      apply Nat.mul_le_mul hh
      exact hrad.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr.le))
    _ = r^4*C*R X Y Z := by ring
    _ ≤ k*(r^(2*k))^2*R X Y Z := Nat.mul_le_mul_right _ hb
    _ ≤ k*(2*x)^2*R X Y Z := by gcongr; omega
    _ = _ := by ring

end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.Legs.geom
#print axioms TriangleArticle.Prescribed.Legs.cost
