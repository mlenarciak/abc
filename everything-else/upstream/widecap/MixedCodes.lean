module
public import MixedHigh
public import MixedRoot
public import Mathlib.Algebra.CharP.Lemmas
public import MixedRetract
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Digit steps and exact scalar costs for a common channel budget. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed
open Finset MvPolynomial OAI.NumberTheory.ABC.Polar
variable {I J : Type} {s p q : ℕ}

def stride (p : ℕ) (x : I × Fin s) := p ^ (s - 1 - x.2.val)

theorem stride_mul (p : ℕ) (x : I × Fin s) :
    stride p x * genWeight p x = p ^ (s-1) := by
  unfold stride genWeight
  rw [← pow_add, Nat.sub_add_cancel (show x.2.val ≤ s - 1 by omega)]

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem linear_frobenius [Fact p.Prime] (A : I → J → ℤ) (a : J × Fin s)
    (v : Vec (I × Fin s) (ZMod p)) (r m : Mon (I × Fin s)) :
    act ((Row.forms A a) ^ stride p a) v (pack (stride p) r m) =
      act (Row.forms A a) (fun u => v (pack (stride p) r u)) m := by
  let L : I → Poly (I × Fin s) (ZMod p) :=
    fun i => (A i a.1 : ZMod p) • X (i,a.2)
  have he (i : I) : L i ^ stride p a =
      (A i a.1 : ZMod p) • (X (i,a.2) ^ stride p (i,a.2) : Poly _ (ZMod p)) := by
    unfold L
    rw [smul_pow]
    have hc : (A i a.1 : ZMod p) ^ stride p a = (A i a.1 : ZMod p) := by
      unfold stride
      rw [← iterateFrobenius_def, map_intCast]
    rw [hc]
    rfl
  change act ((∑ i, L i) ^ (p ^ (s-1-a.2.val))) v _ = _
  rw [sum_pow_char_pow, Row.grad_act _ _ (fun u => v (pack (stride p) r u)), Row.grad_apply]
  unfold act
  rw [Finset.mul_sum,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [show L i ^ p ^ (s - 1 - a.2.val) = _ from he i, mul_smul_comm, map_smul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      extend_monomial, one_smul]
  simp only [Pi.smul_apply, Row.down_apply, Row.slot, pack_add_unit]

theorem card_inputs [Nonempty I] {A : I → J → ℤ} (hA : Moments A) :
    Fintype.card J ≤ Fintype.card I := by
  let T : (J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    LinearMap.pi fun i => ∑ j, (A i j : ℝ) • LinearMap.proj j
  apply card_le_of_injective ℝ T
  rw [injective_iff_map_eq_zero]
  intro v hv
  have he (i : I) : (∑ j, (A i j : ℝ) * v j) = 0 := by
    simpa [T, LinearMap.sum_apply] using congrFun hv i
  have hn := hA.second v
  simp only [he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero] at hn
  by_contra hv'
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv' (funext h)
  have hp : 0 < ∑ j, (v j)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  exact (show 0 < (Fintype.card I : ℝ) * ∑ j, (v j)^2 by positivity).ne hn

theorem scalar_cost (n m s q P : ℕ) (hs : 100 ≤ s) (hq : s^3 ≤ q)
    (hm : m ≤ n) (hp : 0 < P) :
    (n*q*P/102 + m*s*P) / P ≤ n*(q-s-1)/100 := by
  have h1 : 10000*s ≤ q := by
    have hh := Nat.pow_le_pow_left hs 2
    exact (show 10000*s ≤ s^3 by rw [pow_succ]; exact Nat.mul_le_mul_right _ hh).trans hq
  have h2 : 999*q ≤ 1000 * (q-s-1) := by omega
  have hb : 999 * (n * q * P) ≤ 1000 * (n * (q-s-1)) * P := by
    rw [← mul_assoc, mul_left_comm 999 n, mul_left_comm 1000 n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n h2)
  have hc : 10000 * (m * s * P) ≤ n * q * P := by
    rw [← mul_assoc, mul_left_comm 10000]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hm h1)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]
  apply Nat.le_of_mul_le_mul_right _ hp
  have he := Nat.div_mul_le_self (n*q*P/102 + m*s*P) P
  rw [mul_right_comm _ 100 P]
  have h4 := Nat.div_mul_le_self (n*q*P) 102
  rw [mul_assoc 1000 _ P] at hb
  omega

end ABCHeight.Mixed
