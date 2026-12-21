import Equivalence
import TriangleKernel
import PythagoreanABC
import PythagoreanABCEndpoint

/-!
# A denominator between the radical and the full cubic

Supplement to *The abc inequality and 120-degree triangles*.
Use Lean 4.32.0 with the sources at mlenarciak/abc, revision 0567a3c7f9db.
The three equivalences in the cited repository are inputs. Here we also
check Theorem 1 for an arbitrary real quantity between the two bounds.
-/

namespace TriangleArticle

open UniqueFactorizationMonoid
open Triangle (S T)
open TriangleKernel (F)

noncomputable section

/-- A primitive Pythagorean triple, with the leg divisible by three named Y. -/
structure Family (X Y Z : ℕ) : Prop where
  hy : 0 < Y
  hz : 0 < Z
  cop : Y.Coprime Z
  eq : Y^2 + Z^2 = X^2
  three : 3 ∣ Y

def H (X Y : ℕ) : ℕ := X^2 * (X^2 + 2 * Y^2)
def R (X Y Z : ℕ) : ℕ := radical (X*Y*Z)

def lower (X Y _Z : ℕ) : ℝ :=
  (radical (S (X^2) (Y^2) * T (X^2) (Y^2) * H X Y) : ℕ)

def upper (X Y Z : ℕ) : ℝ := ((R X Y Z * F (X^2) (Y^2) : ℕ) : ℝ)

def Estimate (D : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ X Y Z : ℕ, Family X Y Z →
    (H X Y : ℝ)^2 ≤ K * (D X Y Z)^(1+ε)

variable {X Y Z : ℕ}

theorem Family.pos (f : Family X Y Z) : 0 < X := by
  have hy := f.hy
  have h := f.eq
  by_contra! h0
  rw [show X = 0 by omega] at h
  have : 0 < Y^2 := by positivity
  norm_num at h
  omega

theorem Family.lt (f : Family X Y Z) : Y^2 < X^2 := by
  rw [← f.eq]
  exact Nat.lt_add_of_pos_right (pow_pos f.hz _)

theorem Family.coprime (f : Family X Y Z) : (X^2).Coprime (Y^2) := by
  rw [← f.eq, Nat.coprime_self_add_left]
  exact f.cop.symm.pow _ _

theorem Family.sum (f : Family X Y Z) :
    S (X^2) (Y^2) + T (X^2) (Y^2) = H X Y := by
  have e : X^2 - Y^2 = Z^2 := by rw [← f.eq, Nat.add_sub_cancel_left]
  unfold S T H
  rw [e, ← f.eq]
  ring

theorem Family.product_eq (f : Family X Y Z) :
    S (X^2) (Y^2) * T (X^2) (Y^2) * H X Y = (X*Y*Z)^2 * F (X^2) (Y^2) := by
  have e : X^2 - Y^2 = Z^2 := by rw [← f.eq, Nat.add_sub_cancel_left]
  unfold S T H F
  rw [e]
  ring

theorem Family.primitive (f : Family X Y Z) :
    (S (X^2) (Y^2)).Coprime (T (X^2) (Y^2)) :=
  Pythagorean.primitive f.lt f.coprime (dvd_pow f.three (by decide : 2 ≠ 0))

theorem Family.lower_le_upper (f : Family X Y Z) :
    lower X Y Z ≤ upper X Y Z := by
  unfold lower upper R
  rw [f.product_eq]
  have hy := f.hy
  have hF : 0 < F (X^2) (Y^2) := by unfold F; positivity
  norm_cast
  calc
    _ ≤ radical ((X*Y*Z)^2) * radical (F (X^2) (Y^2)) :=
      Nat.le_of_dvd (by positivity) radical_mul_dvd
    _ ≤ _ := by
      rw [radical_pow _ (by decide : 2 ≠ 0)]
      exact Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hF.ne')

/-- The strict comparison immediately before (7), with denominators cleared. -/
theorem Family.cubic (f : Family X Y Z) :
    X^2 * F (X^2) (Y^2) < 2 * H X Y ^ 2 := by
  have hy := f.hy
  have hz := f.hz
  unfold F H
  rw [← f.eq]
  have e : (0 : ℕ) < (Y^2 + Z^2) * (Y^2 + Z^2 + 2*Y^2) * Y^2 * Z^2 := by
    positivity
  linarith only [e]

theorem orientation (e : Y^2 + Z^2 = X^2) : 3 ∣ Y ∨ 3 ∣ Z := by
  have aux : ∀ x y z : ZMod 3, y^2 + z^2 = x^2 → y = 0 ∨ z = 0 := by decide
  have h := congrArg (fun t : ℕ => (t : ZMod 3)) e
  push_cast at h
  simpa only [ZMod.natCast_eq_zero_iff] using aux _ _ _ h

private theorem fromABC (abc : Iut.ClassicalABC)
    (D : ℕ → ℕ → ℕ → ℝ)
    (lo : ∀ X Y Z, Family X Y Z → lower X Y Z ≤ D X Y Z) : Estimate D := by
  intro ε he
  obtain ⟨K,hK,ht⟩ := Pythagorean.of_abc abc ε he
  refine ⟨K, hK, fun X Y Z f => ?_⟩
  have es : X^2 - Y^2 = Z^2 := by rw [← f.eq, Nat.add_sub_cancel_left]
  have hm := ht (X^2) (Y^2) (pow_pos f.hy _) f.lt f.coprime
    (dvd_pow f.three (by decide : 2 ≠ 0)) ⟨X,pow_two _⟩ ⟨Y,pow_two _⟩
    ⟨Z,es.trans (pow_two _)⟩
  rw [f.sum] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by unfold lower; positivity : 0 ≤ lower X Y Z) (lo X Y Z f) (by positivity)) hK.le)

/-- The arithmetic of the exponent loss in passing from the triangle estimate
to the estimate on the three squares. No logarithms are needed. -/
private theorem absorb {x r K ε : ℝ} (hx : 0 < x) (hr : 0 ≤ r)
    (hK : 0 < K) (he : 0 < ε)
    (h : x^8 ≤ K * (r*x^6)^(1+ε/(4+3*ε))) :
    x^2 ≤ K^((4+3*ε)/4) * r^(1+ε) := by
  let t := (4+3*ε)/4
  let δ := ε/(4+3*ε)
  have ht : 0 < t := by unfold t; positivity
  have eh : (1+δ)*t = 1+ε := by
    unfold δ t
    field_simp
    ring
  have ex : (2:ℕ) + (6:ℕ)*(1+ε) = (8:ℕ)*t := by
    unfold t
    push_cast
    ring
  have hp := Real.rpow_pos_of_pos (pow_pos hx 6) (1+ε)
  apply le_of_mul_le_mul_right _ hp
  calc
    x^2 * (x^6)^(1+ε) = (x^8)^t := by
      rw [← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast_mul hx.le,
        ← Real.rpow_natCast x 2, ← Real.rpow_add hx, ex]
    _ ≤ (K * (r*x^6)^(1+δ))^t := Real.rpow_le_rpow (by positivity) h ht.le
    _ = K^t * r^(1+ε) * (x^6)^(1+ε) := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul (by positivity),
        eh, Real.mul_rpow hr (by positivity), mul_assoc]

theorem Family.size (f : Family X Y Z) :
    X^8 ≤ H X Y ^ 2 ∧ F (X^2) (Y^2) ≤ 18*X^6 := by
  have h := f.lt
  constructor
  · have hs : X^4 ≤ H X Y := by unfold H; nlinarith
    simpa only [← pow_mul] using Nat.pow_le_pow_left hs 2
  · unfold F
    calc
      _ ≤ (2*X^2)*(3*X^2)*(3*X^2) := by gcongr <;> omega
      _ = 18*X^6 := by ring

/-- Even the largest allowed denominator implies abc on squares. -/
private theorem toSquares (D : ℕ → ℕ → ℕ → ℝ)
    (lo : ∀ X Y Z, Family X Y Z → lower X Y Z ≤ D X Y Z)
    (hi : ∀ X Y Z, Family X Y Z → D X Y Z ≤ upper X Y Z)
    (test : Estimate D) : Iut.ProofWork.Pythagorean.SquareTripleABC := by
  intro ε he
  let δ := ε/(4+3*ε)
  let t := (4+3*ε)/4
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,ht⟩ := test δ hd
  have localBound {x y z : ℕ} (f : Family x y z) :
      (x:ℝ)^2 ≤ K^t * 18^(1+ε) * (R x y z:ℝ)^(1+ε) := by
    have hx : 0 < x := f.pos
    have hD : 0 ≤ D x y z := le_trans (by unfold lower; positivity) (lo x y z f)
    have hU : D x y z ≤ (18 * (R x y z:ℝ)) * (x:ℝ)^6 := by
      apply (hi x y z f).trans
      unfold upper
      push_cast
      calc
        _ ≤ (R x y z:ℝ) * (18 * (x:ℝ)^6) := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast f.size.2) (by positivity)
        _ = _ := by ring
    have h8 : (x:ℝ)^8 ≤ K * ((18 * (R x y z:ℝ)) * (x:ℝ)^6)^(1+δ) := calc
      _ ≤ (H x y:ℝ)^2 := by exact_mod_cast f.size.1
      _ ≤ _ := (ht x y z f).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hD hU (by positivity)) hK.le
    have hE := absorb (x := (x:ℝ)) (r := 18 * (R x y z:ℝ))
      (by exact_mod_cast hx) (by positivity) hK he h8
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 18) (by positivity), ← mul_assoc] at hE
    exact hE
  refine ⟨K^t * 18^(1+ε), fun y z x hy hz hcop e => ?_⟩
  rcases orientation e with hy3 | hz3
  · simpa only [R, mul_comm, mul_assoc, mul_left_comm] using
      localBound (show Family x y z from ⟨hy,hz,hcop,e,hy3⟩)
  · simpa only [R, mul_comm, mul_assoc, mul_left_comm] using
      localBound (show Family x z y from ⟨hz,hy,hcop.symm,(Nat.add_comm ..).trans e,hz3⟩)

/-- Theorem 1 for every intermediate real denominator. -/
theorem classicalABC_iff (D : ℕ → ℕ → ℕ → ℝ)
    (lo : ∀ X Y Z, Family X Y Z → lower X Y Z ≤ D X Y Z)
    (hi : ∀ X Y Z, Family X Y Z → D X Y Z ≤ upper X Y Z) :
    Iut.ClassicalABC ↔ Estimate D :=
  ⟨fun h => fromABC h D lo, fun h =>
    Iut.ProofWork.Pythagorean.classicalABC_of_squareTripleABC (toSquares D lo hi h)⟩

/-- The full cubic may be retained, as in Theorem 1(iii). -/
theorem full_cubic_iff : Iut.ClassicalABC ↔ Estimate upper :=
  classicalABC_iff _ (fun _ _ _ f => f.lower_le_upper) (fun _ _ _ _ => le_rfl)

/-- No constant works at ε = 0, even with the cubic factor left intact.
The all-log-powers statement in Proposition 2 is a separate argument. -/
theorem linear_endpoint (B : ℕ) :
    ∃ X Y Z, Family X Y Z ∧ B * (R X Y Z * F (X^2) (Y^2)) < H X Y ^ 2 := by
  obtain ⟨y,z,x,hy,hz,hcop,e,h⟩ :=
    Iut.ProofWork.Pythagorean.linear_bound_fails (2*B)
  have aux {a b : ℕ} (f : Family x a b) (hh : 2*B*R x a b < x^2) :
      B * (R x a b * F (x^2) (a^2)) < H x a ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    calc
      _ = (2*B*R x a b) * F (x^2) (a^2) := by ring
      _ ≤ x^2 * F (x^2) (a^2) := Nat.mul_le_mul_right _ hh.le
      _ < _ := f.cubic
  rcases orientation e with hy3 | hz3
  · have f : Family x y z := ⟨hy,hz,hcop,e,hy3⟩
    exact ⟨x,y,z,f,aux f (by simpa only [R,mul_comm,mul_left_comm,mul_assoc] using h)⟩
  · have f : Family x z y := ⟨hz,hy,hcop.symm,(Nat.add_comm ..).trans e,hz3⟩
    exact ⟨x,z,y,f,aux f (by simpa only [R,mul_comm,mul_left_comm,mul_assoc] using h)⟩


end

end TriangleArticle

#print axioms TriangleArticle.classicalABC_iff
#print axioms TriangleArticle.full_cubic_iff
#print axioms TriangleArticle.linear_endpoint
