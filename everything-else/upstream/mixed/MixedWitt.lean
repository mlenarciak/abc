module
public import MixedLinear
public import MixedEnergy
public import SharedPolar

/-! The two weight gradings of the triangular Witt distribution system. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed
open Finset MvPolynomial OAI.NumberTheory.ABC.Polar
variable {I J : Type} {s p : ℕ}

def energy (p : ℕ) (x : I × Fin s) : ℕ := x.2.val * p ^ x.2.val

theorem energy_le (p t : ℕ) (m : Mon (I × Fin s)) (h : ∀ x ∈ m.support, x.2.val ≤ t) :
    wt (energy p) m ≤ t * wt (genWeight p) m := by
  simp only [wt, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, energy, genWeight]
  rw [Finset.mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm t]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h x hx))

theorem global_energy (p D : ℕ) (m : Mon (I × Fin s)) (a : J × Fin s)
    (h : wt (genWeight p) m + genWeight p a ≤ D) :
    wt (energy p) m + energy p a ≤ s * D := by
  refine le_trans ?_ (Nat.mul_le_mul_left s h)
  rw [mul_add]
  exact Nat.add_le_add (energy_le p s m (fun x _ => x.2.isLt.le))
    (Nat.mul_le_mul_right _ a.2.isLt.le)

theorem low_slots (hp : 1 < p) (m : Mon (I × Fin s)) (h : Fin s)
    (hw : wt (genWeight p) m = p ^ h.val)
    (hne : ∀ i, m ≠ Finsupp.single (i,h) 1) :
    wt (energy p) m < h.val * p ^ h.val := by
  have hh (x : I × Fin s) (hx : x ∈ m.support) : x.2.val < h.val := by
    have hl : Finsupp.single x 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    obtain ⟨z,hz⟩ := exists_add_of_le hl
    have hwt : p ^ x.2.val + wt (genWeight p) z = p ^ h.val := by
      rw [hz, map_add, wt_single, one_mul] at hw
      exact hw
    by_contra! hge
    have hpow := Nat.pow_le_pow_right (show 0 < p by omega) hge
    have hzero : wt (genWeight p) z = 0 := by omega
    have hzero' := wt_zero (fun y : I × Fin s => pow_pos (show 0 < p by omega) y.2.val)
      (w := genWeight p) hzero
    have he : x.2 = h := by
      apply Fin.ext
      exact le_antisymm (le_of_not_gt (fun hlt => by
        have := Nat.pow_lt_pow_right hp hlt; omega)) hge
    apply hne x.1
    rw [hz,hzero',add_zero,←he]
  have hp0 : 0 < p ^ h.val := pow_pos (show 0 < p by omega) _
  have hm : m ≠ 0 := by
    intro he
    rw [he,map_zero] at hw
    exact hp0.ne hw
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr hm
  have := hh x hx
  have hl := energy_le p (h.val-1) m (fun y hy => by have := hh y hy; omega)
  rw [hw] at hl
  exact lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_right (by omega) hp0)

variable [Fintype I] [Fintype J] [NeZero s] [Fact p.Prime]

omit [Fintype J] [NeZero s] in
theorem forms_linear (A : I → J → ℤ) (i : I) (j : J) (h : Fin s) :
    (Row.forms A (j,h) : Poly (I × Fin s) (ZMod p)).coeff (Finsupp.single (i,h) 1) =
      (A i j : ZMod p) := by
  classical
  unfold Row.forms
  change MvPolynomial.lcoeff (ZMod p) (Finsupp.single (i,h) 1) (∑ k, (A k j : ZMod p) • (X (k,h) : Poly _ (ZMod p))) = _
  rw [map_sum, sum_eq_single i]
  · simp [MvPolynomial.lcoeff_apply, MvPolynomial.X, coeff_monomial]
  · intro k _ hki
    have hn : Finsupp.single (k,h) 1 ≠ Finsupp.single (i,h) (1 : ℕ) := by
      intro he
      have hh := DFunLike.congr_fun he (k,h)
      simp [hki] at hh
    simp [MvPolynomial.lcoeff_apply, MvPolynomial.X, coeff_monomial, hn]
  · simp

theorem witt_low (A : I → J → ℤ) (a : J × Fin s) (m : Mon (I × Fin s))
    (hm : m ∈ (image (K := ZMod p) p A a - Row.forms A a).support) :
    wt (energy p) m < energy p a := by
  have hL : IsWeightedHomogeneous (genWeight p) (Row.forms A a : Poly _ (ZMod p)) (genWeight p a) :=
    weight_forms _ A (fun h => p ^ h.val) a
  have he : IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A a - Row.forms A a)
      (genWeight p a) := (image_isWeightedHomogeneous A a).sub hL
  refine low_slots (Fact.out (p := p.Prime)).one_lt m a.2 (he (mem_support_iff.mp hm)) ?_
  intro i hi
  subst m
  replace hm := mem_support_iff.mp hm
  rw [coeff_sub] at hm
  exact hm (sub_eq_zero.mpr ((image_coeff (K := ZMod p) p A i a.1 a.2).trans
    (forms_linear A i a.1 a.2).symm))

end ABCHeight.Mixed
