import WittFlagPivot

/-!
# A polynomial with independent arc coordinates

Introduce independent scalar entries for the terms p^j [t^(h-j)].
Each uses just coordinate j in characteristic p. Witt addition of these
entries and an arbitrary translated vector is polynomial. Teichmüller
dilation then realizes the original plane.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

def stair (p h j : ℕ) := (h-j)*p^j

def stairWt (p h : ℕ) (e : Exp) := e.sum fun j l => stair p h j * l

def singleSlot (p : ℕ) (j : ℕ) {A : Type*} (x : A) [Zero A] : WittVector p A :=
  WittVector.mk p fun l => if l = j then x else 0

def flagSlots (p h : ℕ) [Fact p.Prime] (k : Type*) [Field k] :
    WittVector p (MP k) :=
  ∑ j ∈ range (h+1), singleSlot p j (MvPolynomial.X j)

def translated (h : ℕ) (P : MP k) (R : WittVector p k) : MP k :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (flagSlots p h k + WittVector.map MvPolynomial.C R).coeff P

def slotValues (p h : ℕ) (t u : k) : ℕ → k := fun j =>
  t ^ stair p h j * (u⁻¹)^(p^j)

theorem slots_scaled (t u : k) (hu : u ≠ 0) (h : ℕ) :
    teichmuller p u * WittVector.map (MvPolynomial.eval (slotValues p h t u))
      (flagSlots p h k) =
        ∑ j ∈ range (h+1), (p : WittVector p k)^j * teichmuller p (t^(h-j)) := by
  rw [flagSlots,map_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm ((p : WittVector p k)^j)]
  ext1 l
  rw [scale_coeff,scale_coeff,WittVector.map_coeff]
  change u^(p^l) * MvPolynomial.eval _
    (if l = j then MvPolynomial.X j else 0) = _
  split
  · subst l
    rw [MvPolynomial.eval_X,coeff_p_pow,mul_one]
    rw [slotValues,stair,pow_mul,mul_left_comm,← mul_pow,mul_inv_cancel₀ hu,one_pow,mul_one]
  · next hj => rw [map_zero,coeff_p_pow_eq_zero _ _ hj,mul_zero,mul_zero]

omit [CharP k p] in
theorem translated_eval (h : ℕ) (P : MP k) (R : WittVector p k) (v : ℕ → k) :
    MvPolynomial.eval v (translated h P R) =
      MvPolynomial.eval (WittVector.map (MvPolynomial.eval v) (flagSlots p h k) + R).coeff P := by
  have hc : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id k := RingHom.ext fun t => MvPolynomial.eval_C t
  have hw : WittVector.map (MvPolynomial.eval v) (WittVector.map MvPolynomial.C R) = R := by
    ext1 j
    exact MvPolynomial.eval_C _
  rw [translated,MvPolynomial.map_eval₂Hom,hc]
  simp_rw [← WittVector.map_coeff,map_add,hw]
  rfl

theorem plane_scaled (h : ℕ) (P : MP k) (R : WittVector p k) (i : ℕ)
    (t u : k) (hu : u ≠ 0) :
    ((plane h (layer p P i) R).map (Polynomial.evalRingHom t)).eval u =
      u^i * MvPolynomial.eval (slotValues p h t u) (translated h (layer p P i) R) := by
  rw [plane_eval,translated_eval,← layer_scale,mul_add,slots_scaled t u hu]
  rfl

theorem slot_monomial (p h : ℕ) (t u : k) (e : Exp) :
    (∏ j ∈ e.support, slotValues p h t u j ^ e j) =
      t^(stairWt p h e) * (u⁻¹)^(wt p e) := by
  simp_rw [slotValues,mul_pow,← pow_mul]
  rw [Finset.prod_mul_distrib,stairWt,wt,Finsupp.sum,Finsupp.sum,
    Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]

theorem plane_torus (h : ℕ) (P : MP k) (R : WittVector p k) (i : ℕ)
    (t u : k) (hu : u ≠ 0) :
    let G := translated h (layer p P i) R
    ((plane h (layer p P i) R).map (Polynomial.evalRingHom t)).eval u =
      ∑ e ∈ G.support, u^i * (G.coeff e * (t^(stairWt p h e) * (u⁻¹)^(wt p e))) := by
  dsimp only
  rw [plane_scaled _ _ _ _ _ _ hu,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [slot_monomial]

end ABCHeight.WittArc
