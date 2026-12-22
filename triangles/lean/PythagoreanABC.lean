/-
Max Lenarciak. Part of the triangle supplement, released under Apache 2.0.
The namespace Iut.ProofWork.Pythagorean belongs to this project.
-/
import Iut.Abc.Classical
import PythagoreanABCTransfer
import Mathlib.Tactic

/-! # Classical abc on primitive right triangles

The restricted assertion asks for the abc bound on the triples of squares
coming from primitive integer right triangles. The change in exponent
below absorbs the new factors introduced by Euclid's parametrization.
-/

namespace Iut.ProofWork.Pythagorean

open UniqueFactorizationMonoid

def SquareTripleABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → x.Coprime y →
    x^2+y^2=z^2 → (z:ℝ)^2 ≤ C * ((radical (x*y*z) : ℕ) : ℝ)^(1+ε)

theorem squareTripleABC_of_classicalABC (h : ClassicalABC) : SquareTripleABC := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  refine ⟨C,fun x y z hx hy hxy hsum => ?_⟩
  have hrad : radical (x^2*y^2*z^2) = radical (x*y*z) := by
    rw [← mul_pow, ← mul_pow, radical_pow _ (by decide : 2 ≠ 0)]
  have hb := hC (x^2) (y^2) (z^2) (by positivity) (by positivity)
    ((hxy.pow_left 2).pow_right 2) hsum
  simpa only [Nat.cast_pow, hrad] using hb

private theorem absorb_cost {ε δ t K c R : ℝ}
    (hK : 0 < K) (hc : 0 < c) (hR : 0 < R) (ht : 0 < t)
    (he : (1+δ)*t = 1+ε) (hs : (1-3*δ)*t = 1)
    (h : c^4 ≤ K * (8*R*c^3)^(1+δ)) :
    c ≤ Real.exp (t*(Real.log K+(1+δ)*Real.log 8))*R^(1+ε) := by
  have hlog := Real.log_le_log (pow_pos hc 4) h
  rw [Real.log_pow, Real.log_mul hK.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (pow_ne_zero _ hc.ne'),
    Real.log_mul (by norm_num) hR.ne', Real.log_pow] at hlog
  norm_num1 at hlog
  have hlin : (1-3*δ)*Real.log c ≤ Real.log K + (1+δ)*Real.log 8 + (1+δ)*Real.log R := by
    linarith only [hlog]
  have hm := mul_le_mul_of_nonneg_right hlin ht.le
  have hcost : Real.log c ≤ t*(Real.log K+(1+δ)*Real.log 8) + (1+ε)*Real.log R := by
    calc
      Real.log c = ((1-3*δ)*Real.log c)*t := by rw [mul_right_comm, hs, one_mul]
      _ ≤ _ := hm
      _ = _ := by rw [add_mul, mul_right_comm (1+δ), he]; ring
  rw [← Real.log_le_log_iff hc (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR _)),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hR _).ne', Real.log_exp, Real.log_rpow hR]
  exact hcost

/-- Proving abc only on the squared primitive Pythagorean triples suffices
for ordinary integer abc, with the constant still uniform in the input. -/
theorem classicalABC_of_squareTripleABC (h : SquareTripleABC) : ClassicalABC := by
  intro ε hε
  let δ := ε / (4+3*ε)
  let t := (4+3*ε)/4
  have hden : 0 < 4+3*ε := by linarith
  have hd : 0 < δ := div_pos hε hden
  have ht : 0 < t := by dsimp [t]; positivity
  have he : (1+δ)*t = 1+ε := by dsimp [δ,t]; field_simp; ring
  have hs : (1-3*δ)*t = 1 := by dsimp [δ,t]; field_simp; ring
  obtain ⟨C,hC⟩ := h δ hd
  let K := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.exp (t*(Real.log K+(1+δ)*Real.log 8)), fun a b c ha hb hab habc => ?_⟩
  obtain ⟨x,y,z,hx,hy,hxy,hpy,hlarge,hrad⟩ := transfer a b c ha hb hab habc
  let R : ℝ := (radical (a*b*c) : ℕ)
  let S : ℝ := (radical (x*y*z) : ℕ)
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast Nat.radical_pos (a*b*c)
  have hS : 0 < S := by dsimp only [S]; exact_mod_cast Nat.radical_pos (x*y*z)
  have hc : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  apply absorb_cost hK hc hR ht he hs
  calc
    (c:ℝ)^4 ≤ (z:ℝ)^2 := by exact_mod_cast hlarge
    _ ≤ C * S^(1+δ) := hC x y z hx hy hxy hpy
    _ ≤ K * S^(1+δ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hS.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS.le
      (by dsimp only [S,R]; exact_mod_cast hrad : S ≤ 8*R*(c:ℝ)^3) (by linarith)) hK.le

theorem classicalABC_iff_squareTripleABC : ClassicalABC ↔ SquareTripleABC :=
  ⟨squareTripleABC_of_classicalABC,classicalABC_of_squareTripleABC⟩

#print axioms classicalABC_iff_squareTripleABC

end Iut.ProofWork.Pythagorean
