import WittPentRow
import WittPentLeads

/-! # The ordinary cost at every digit of either interval -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open MvPolynomial
variable {k : Type*} [Field k] {p r u v y q n : ℕ} [Fact p.Prime] {Y Q G : MP k}

lemma row_left (hu : cDigit p ≤ u) (hv : v < p)
    (hY : Cost p y Y) (hQ : Cost p q Q) (hG : Cost p q G)
    (hshape : q*r ≤ y+3*q)
    (hpow : 0 < fine p v → r*u < 2*p)
    (hbudget : q*(2*p-r*u)+(y+3*q)*u ≤ n+q*p) :
    Cost p (n+v) (row p r u v Y Q G (z0 p) (X 1) (lowV p) : MP k) := by
  have hL : Cost p (y+3*q) (G^r-Y*Q^3) :=
    ((hG.pow _).mono hshape).sub ((hY.mul (hQ.pow _)).mono (by omega))
  apply correction_left hu hv hY hQ hL (hG.pow _) _ _ hbudget
  · intro hz
    rw [lastDigit_zero hz,mul_zero]
  · intro hw
    have hc := Nat.sub_pos_of_lt (hpow hw)
    have hq := Nat.mul_le_mul_left q (show 1 ≤ 2*p-r*u from hc)
    rw [mul_one] at hq
    refine ⟨hq,?_⟩
    rw [show q*(2*p-r*u)-q=q*(2*p-r*u-1) by rw [Nat.mul_sub q _ 1,mul_one]]
    exact (hG.pow _).mul (lastDigit_left (cost_z _) (cost_one _) (cost_lowV _))

lemma first_left (hu : cDigit p ≤ u) (hu' : u < p) (hv : v < p) :
    Cost p (p^2+p*u+v) (firstLeft p u v : MP k) := by
  refine ((cost_three _).mono (by omega)).sub ?_
  apply row_left hu hv (Cost.one p) (lowX_pow p) (cost_two p) (by omega) (by intro; omega)
  have := congrArg (p * ·) (Nat.sub_add_cancel (by omega : 2*u ≤ 2*p))
  nlinarith only [this]

variable [CharP k p] [Infinite k]

lemma mid_pos (hv : v < p) (hr : 3*u ≤ 2*p) (hw : 0 < fine p v) :
    3*u < 2*p := by
  have := (fine_shape hv hw).1
  omega

lemma mid_left (hu : cDigit p ≤ u) (hv : v < p) (hr : 3*u ≤ 2*p) :
    Cost p (2*p^2+p*u+v) (midLeft p u v : MP k) := by
  refine (cost_leftB.mono (by omega)).sub ?_
  apply row_left hu hv (cost_two _) ((cost_lowV _).pow _) cost_leftW
    (by omega) (mid_pos hv hr)
  have := congrArg (2*p * ·) (Nat.sub_add_cancel hr)
  nlinarith only [this]

end ABCHeight.WittArc.Pent
