import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.Tactic.Ring

/-! # The reciprocal chart for Witt vectors -/

noncomputable section

namespace ABCHeight.WittArc

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k l : Type*} [CommRing k] [CommRing l]

/-- Delete the first coordinate, without any Frobenius twist. -/
def drop (W : WittVector p k) : WittVector p k :=
  WittVector.mk p (fun j => W.coeff (j + 1))

omit hp [CommRing k] in
theorem drop_coeff (W : WittVector p k) (j : ℕ) :
    (drop W).coeff j = W.coeff (j + 1) := rfl

theorem drop_map (f : k →+* l) (W : WittVector p k) :
    WittVector.map f (drop W) = drop (WittVector.map f W) := rfl

theorem drop_V (W : WittVector p k) : drop (verschiebung W) = W := by
  ext j
  rfl

theorem teich_add_V (x : k) (W : WittVector p k) (j : ℕ) :
    (teichmuller p x + verschiebung W).coeff (j+1) = W.coeff j := by
  have hd : ∀ i, (teichmuller p x).coeff i = 0 ∨ (verschiebung W).coeff i = 0 := by
    rintro (_|i)
    · exact .inr rfl
    · exact .inl rfl
  rw [coeff_add_of_disjoint (j+1) _ _ hd, teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
    zero_add]
  rfl

theorem split_W (W : WittVector p k) :
    teichmuller p (W.coeff 0) + verschiebung (drop W) = W := by
  ext j
  cases j with
  | zero => rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]
  | succ j => exact teich_add_V _ _ _

theorem V_drop (W : WittVector p k) (h : W.coeff 0 = 0) :
    verschiebung (drop W) = W := by
  simpa only [h, teichmuller_zero, zero_add] using split_W W

variable [CharP k p] [CharP l p]

theorem F_teich (x : k) :
    WittVector.frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
  rw [WittVector.frobenius_eq_map_frobenius, map_teichmuller, _root_.frobenius_def]

theorem teich_mul_V (x : k) (W : WittVector p k) :
    teichmuller p x * verschiebung W = verschiebung (teichmuller p (x^p) * W) := by
  rw [mul_comm, ← verschiebung_mul_frobenius, F_teich, mul_comm]

theorem scale_coeff (x : k) (Z : WittVector p k) (j : ℕ) :
    (teichmuller p x * Z).coeff j = x^(p^j) * Z.coeff j := by
  induction j generalizing x Z with
  | zero => rw [mul_coeff_zero, teichmuller_coeff_zero, pow_zero, pow_one]
  | succ j ih =>
    have eq : teichmuller p x * Z =
        teichmuller p (x * Z.coeff 0) + verschiebung (teichmuller p (x^p) * drop Z) := by
      rw [map_mul, ← teich_mul_V, ← mul_add, split_W]
    rw [eq, teich_add_V, ih, drop_coeff, ← pow_mul, pow_succ']


private def BUnit (W : WittVector p k) : (WittVector p k)ˣ :=
  WittVector.mkUnit (a := 1) (A := 1 - verschiebung W) (by
    change constantCoeff (1 - verschiebung W) = _
    rw [map_sub]
    change (1 : WittVector p k).coeff 0 - (verschiebung W).coeff 0 = _
    rw [one_coeff_zero, verschiebung_coeff_zero, sub_zero]
    rfl)

/-- The reciprocal of the principal unit with negative tail W. -/
def B (W : WittVector p k) : WittVector p k := ↑(BUnit W)⁻¹

theorem mul_B (W : WittVector p k) : (1 - verschiebung W) * B W = 1 := by
  exact Units.mul_inv (BUnit W)

theorem B_mul (W : WittVector p k) : B W * (1 - verschiebung W) = 1 := by
  rw [mul_comm, mul_B]

theorem B_unique (W A : WittVector p k) (h : A * (1 - verschiebung W) = 1) :
    A = B W := by
  calc A = A * ((1 - verschiebung W) * B W) := by rw [mul_B, mul_one]
       _ = B W := by rw [← mul_assoc, h, one_mul]

theorem B_map (f : k →+* l) (W : WittVector p k) :
    WittVector.map f (B W) = B (WittVector.map f W) := by
  apply B_unique
  simpa only [map_mul, map_one, map_sub, map_verschiebung] using
    congrArg (WittVector.map f) (B_mul W)

theorem B_zero (W : WittVector p k) : (B W).coeff 0 = 1 := by
  have h := congrArg (constantCoeff : WittVector p k →+* k) (B_mul W)
  rw [map_mul, map_sub, map_one] at h
  change (B W).coeff 0 * (1 - (verschiebung W).coeff 0) = 1 at h
  simpa only [verschiebung_coeff_zero, sub_zero, mul_one] using h

theorem reciprocal (x : k) (W : WittVector p k) :
    let Z := teichmuller p x * B (W + teichmuller p (x^p))
    let Z' := -(teichmuller p x * B W)
    Z + Z' + (p : WittVector p k) * Z * Z' = 0 := by
  have h := B_mul (W + teichmuller p (x^p))
  rw [map_add, ← F_teich, verschiebung_frobenius, F_teich] at h
  dsimp only
  linear_combination
    teichmuller p x * B W * h -
    teichmuller p x * B (W + teichmuller p (x^p)) * (B_mul W)

end ABCHeight.WittArc
