import Mathlib

namespace ABCFanout.CyclotomicOrder

/-- If q divides the order after powering, all j copies of q lift.
Primality of q is unnecessary. -/
theorem lift_order {G : Type*} [Monoid G] (w : G) {q : ℕ} (hq : q ≠ 0) (j : ℕ)
    (divides : q ∣ orderOf (w ^ (q ^ j))) :
    orderOf w = q ^ j * orderOf (w ^ (q ^ j)) := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    have powid : w ^ (q ^ (j+1)) = (w ^ q) ^ (q ^ j) := by
      rw [pow_succ', pow_mul]
    rw [powid] at divides ⊢
    have d : q ∣ orderOf w :=
      divides.trans ((orderOf_pow_dvd _).trans (orderOf_pow_dvd _))
    have step : q * orderOf (w^q) = orderOf w := by
      rw [orderOf_pow_of_dvd hq d, Nat.mul_div_cancel' d]
    calc
      orderOf w = q * orderOf (w^q) := step.symm
      _ = q ^ (j+1) * orderOf ((w^q)^(q^j)) := by
        rw [ih (w^q) divides, pow_succ']
        ac_rfl

theorem order_six {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {v : ZMod p}
    (eqn : v^2-v+1=0) : orderOf v=6 := by
  have two : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2:ℕ) : ZMod p)=0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have three : (3 : ZMod p) ≠ 0 := by
    change ¬ ((3:ℕ) : ZMod p)=0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have cube : v^3 = -1 := by linear_combination (v+1)*eqn
  have notCube : v^3 ≠ 1 := by
    intro h
    apply two
    linear_combination cube-h
  have notSquare : v^2 ≠ 1 := by
    intro h
    have hv : v=2 := by linear_combination h-eqn
    apply three
    rw [hv] at eqn
    linear_combination eqn
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<6)
  · calc
      v^6 = (v^3)^2 := by ring
      _ = 1 := by rw [cube]; norm_num
  · intro l hl hd
    have one : l=2 ∨ l=3 := by
      have hh := hl.dvd_mul.mp (show l ∣ 2*3 from hd)
      rcases hh with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp h)
    rcases one with rfl|rfl
    · exact notCube
    · exact notSquare

theorem order_of_factor {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {C U : ZMod p} (hC : C ≠ 0) {d : ℕ}
    (hK : (C^d)^2 - C^d*U^d + (U^d)^2 = 0) :
    orderOf ((U/C)^d) = 6 := by
  apply order_six hp
  rw [div_pow]
  field_simp [hC]
  linear_combination hK

/-- Full order after stripping the displayed powers of 2 and 3. -/
theorem factor_order_lift {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {C U : ZMod p} (hC : C ≠ 0) (d₀ i j : ℕ)
    (hK : (C^(d₀*2^i*3^j))^2 - C^(d₀*2^i*3^j)*U^(d₀*2^i*3^j)
        + (U^(d₀*2^i*3^j))^2 = 0) :
    orderOf ((U/C)^d₀)=6*2^i*3^j := by
  let g := U/C
  have h : orderOf (((g^d₀)^(2^i))^(3^j))=6 := by
    simpa only [g, ← pow_mul] using order_of_factor hp hC hK
  have e3 := lift_order ((g^d₀)^(2^i)) (q:=3) (by decide) j
    (by rw [h]; decide)
  rw [h] at e3
  have e2 := lift_order (g^d₀) (q:=2) (by decide) i (by rw [e3]; exact dvd_mul_of_dvd_right (by decide : 2 ∣ 6) _)
  rw [e3] at e2
  change orderOf (g^d₀)=_
  rw [e2]
  ac_rfl

theorem prime_congruence {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {C U : ZMod p} (hC : C ≠ 0) (hU : U ≠ 0) (d₀ i j : ℕ)
    (hK : (C^(d₀*2^i*3^j))^2 - C^(d₀*2^i*3^j)*U^(d₀*2^i*3^j)
        + (U^(d₀*2^i*3^j))^2 = 0) :
    6*2^i*3^j ∣ p-1 := by
  rw [← factor_order_lift hp hC d₀ i j hK]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ (div_ne_zero hU hC))

#print axioms prime_congruence
end ABCFanout.CyclotomicOrder
