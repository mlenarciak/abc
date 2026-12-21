import SquareDescent

/-!
# Three cubic cofactors in a primitive sum

In fact no coprimality is required. The product of two forms is
(ab)^2 + 3*(a+b)^4. A square would give a point of the (3,4) shape.
The proof also treats signed inputs so that the three choices are symmetric.
-/

namespace FourMarks

private theorem int_point {x y z d : ℤ} (hy : 0 < y) (hd : 0 < d)
    (hx : x = y+3*d) (hz : z = x+4*d) : ¬ IsSquare (x*y*z*d) := by
  intro hs
  have hx' : 0 ≤ x := by omega
  have hz' : 0 ≤ z := by omega
  lift x to ℕ using hx'
  lift y to ℕ using hy.le
  lift z to ℕ using hz'
  lift d to ℕ using hd.le
  have hr : Ray 3 4 x y z d := ⟨by omega,by omega,by omega,by omega⟩
  apply no_point (by unfold Good; decide : Good 3 4) hr
  apply Int.isSquare_natCast_iff.mp
  push_cast
  exact hs

def cofactor (a b : ℤ) := (a+b)^2 + (a+b)*a + a^2

theorem form_identity (a b : ℤ) :
    cofactor a b * cofactor b a = (a*b)^2 + 3*((a+b)^2)^2 := by
  unfold cofactor
  ring

theorem signed_pair {a b : ℤ} (hp : a+b ≠ 0) (hn : a ≠ b) :
    ¬ IsSquare (cofactor a b * cofactor b a) := by
  intro hs
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  let d := (a+b)^2
  let x := 2*(|r|-a*b)
  let y := x-3*d
  let z := x+4*d
  have hd : 0 < d := sq_pos_of_ne_zero hp
  have hh : |r|^2 = (a*b)^2 + 3*d^2 := by rw [sq_abs,← hr,form_identity]
  have hlt : |a*b| < |r| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,hh]
    exact lt_add_of_pos_right _ (by positivity)
  have hx : 0 < x := by unfold x; linarith only [hlt,le_abs_self (a*b)]
  have hz : 0 < z := by unfold z; positivity
  have he : y*z = x*(a-b)^2 := by
    unfold y z x d
    unfold d at hh
    linear_combination 4 * hh
  have hy : 0 < y := by
    have hh' : 0 < y*z := he.symm ▸ mul_pos hx (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    exact pos_of_mul_pos_left hh' hz.le
  apply int_point hy hd (show x=y+3*d by unfold y; omega) (show z=x+4*d by rfl)
  rw [mul_assoc x y z,he,show x*(x*(a-b)^2)*d=(x*(a-b)*(a+b))^2 by unfold d; ring]
  exact IsSquare.sq _

/-- All three products at once. The middle term a^2-ab+b^2 is
written over ℤ to avoid truncated subtraction. -/
theorem three_cofactors {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (h : a+b=c) (hne : a ≠ b) :
    let A := c^2+c*a+a^2
    let B := c^2+c*b+b^2
    let C := a^2-a*b+b^2
    ¬ IsSquare (A*B) ∧ ¬ IsSquare (A*C) ∧ ¬ IsSquare (B*C) := by
  dsimp only
  constructor
  · have he : (c^2+c*a+a^2)*(c^2+c*b+b^2) = cofactor a b * cofactor b a := by
      unfold cofactor; rw [← h]; ring
    rw [he]
    exact signed_pair (by omega) hne
  constructor
  · have he : (c^2+c*a+a^2)*(a^2-a*b+b^2) = cofactor b (-c) * cofactor (-c) b := by
      unfold cofactor; rw [← h]; ring
    rw [he]
    exact signed_pair (by omega) (by omega)
  · have he : (c^2+c*b+b^2)*(a^2-a*b+b^2) = cofactor a (-c) * cofactor (-c) a := by
      unfold cofactor; rw [← h]; ring
    rw [he]
    exact signed_pair (by omega) (by omega)

end FourMarks

#print axioms FourMarks.form_identity
#print axioms FourMarks.signed_pair
#print axioms FourMarks.three_cofactors
