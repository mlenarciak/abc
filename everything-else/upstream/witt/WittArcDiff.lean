import WittArc

/-! # Triangular differences in the Witt charts -/

noncomputable section

namespace ABCHeight.WittArc

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k]

/-- At the first possibly different coordinate, Witt subtraction is ordinary subtraction. -/
theorem sub_coeff_eq (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    (W - Z).coeff j = W.coeff j - Z.coeff j := by
  induction j generalizing W Z with
  | zero => exact map_sub (constantCoeff : WittVector p k →+* k) W Z
  | succ j ih =>
    have hW : W - Z = verschiebung (drop W - drop Z) := by
      calc
        W - Z = (teichmuller p (W.coeff 0) + verschiebung (drop W)) -
            (teichmuller p (Z.coeff 0) + verschiebung (drop Z)) := by rw [split_W, split_W]
        _ = _ := by rw [h 0 (Nat.succ_pos _), add_sub_add_left_eq_sub, map_sub]
    rw [hW, verschiebung_coeff_succ, ih, drop_coeff, drop_coeff]
    exact fun i hi => h (i+1) (Nat.succ_lt_succ hi)

theorem sub_low_zero (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    ∀ i < j, (W - Z).coeff i = 0 := by
  intro i hi
  rw [sub_coeff_eq W Z i (fun r hr => h r (lt_trans hr hi)), h i hi, sub_self]

theorem low_eq_of_sub_zero (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, (W - Z).coeff i = 0) :
    ∀ i < j, W.coeff i = Z.coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    apply sub_eq_zero.mp
    rw [← sub_coeff_eq W Z i (fun r hr => ih r hr (lt_trans hr hi)), h i hi]

theorem add_coeff_diff (W Z A : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    (W + A).coeff j - (Z + A).coeff j = W.coeff j - Z.coeff j := by
  have he : ∀ i < j, (W + A).coeff i = (Z + A).coeff i := by
    apply low_eq_of_sub_zero
    rw [add_sub_add_right_eq_sub]
    exact sub_low_zero _ _ _ h
  rw [← sub_coeff_eq _ _ _ he, add_sub_add_right_eq_sub, sub_coeff_eq W Z j h]

variable [CharP k p]

theorem mul_lead_coeff (W A : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = 0) (hA : A.coeff 0 = 1) :
    (W * A).coeff j = W.coeff j := by
  induction j generalizing W A with
  | zero => rw [mul_coeff_zero, hA, mul_one]
  | succ j ih =>
    have he := V_drop W (h 0 (Nat.succ_pos _))
    calc
      (W * A).coeff (j+1) = (verschiebung (drop W) * A).coeff (j+1) := by rw [he]
      _ = (drop W * WittVector.frobenius A).coeff j := by
         rw [← verschiebung_mul_frobenius, verschiebung_coeff_add_one]
      _ = (drop W).coeff j := ih _ _ (fun i hi => h _ (Nat.succ_lt_succ hi)) (by
        rw [coeff_frobenius_charP, hA, one_pow])
      _ = _ := rfl

theorem B_sub (W Z : WittVector p k) :
    B W - B Z = verschiebung ((W - Z) * WittVector.frobenius (B W * B Z)) := by
  rw [verschiebung_mul_frobenius, map_sub]
  linear_combination B Z * (B_mul W) - B W * (B_mul Z)

theorem B_coeff_diff (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    (B W).coeff (j+1) - (B Z).coeff (j+1) = W.coeff j - Z.coeff j := by
  have hA : (WittVector.frobenius (B W * B Z)).coeff 0 = 1 := by
    rw [coeff_frobenius_charP, mul_coeff_zero, B_zero, B_zero, one_mul, one_pow]
  have hw := sub_low_zero W Z j h
  have he : ∀ i < j+1, (B W).coeff i = (B Z).coeff i := by
    apply low_eq_of_sub_zero
    rw [B_sub]
    rintro (_|i) hi
    · exact verschiebung_coeff_zero _
    · have h' := Nat.lt_of_succ_lt_succ hi
      rw [verschiebung_coeff_succ, mul_lead_coeff _ _ i (fun r hr =>
            hw r (lt_trans hr h')) hA, hw i h']
  rw [← sub_coeff_eq _ _ _ he, B_sub, verschiebung_coeff_add_one,
    mul_lead_coeff _ _ _ hw hA, sub_coeff_eq W Z j h]

end ABCHeight.WittArc
