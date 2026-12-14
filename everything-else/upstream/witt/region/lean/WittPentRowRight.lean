import WittPentRowLeft
import WittPentCompare
import WittPentCancel

/-! # The shifted cost at every digit of either interval -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open MvPolynomial
variable {k : Type*} [Field k] {p r u v y q n : ℕ} [Fact p.Prime] {Y Q G B : MP k}

lemma row_right (hu : cDigit p ≤ u) (hu' : u < p) (hv : v < p)
    (hY : Cost p y Y) (hQ : Cost p q Q) (hG : Cost p (q+p) G)
    (hL : Cost p (5*p) (G^r-Y*Q^3)) (hc : y+3*q=6*p)
    (hr : r*u ≤ 2*p) (hw : 0 < fine p v → r*u < 2*p)
    (hE : Cost p q (G-Q*z0 p ^p))
    (hbudget : (q+p)*(2*p-r*u)+6*p*u=n)
    (hB : Cost p (n-p^2) (Q^p*B-G^(2*p))) :
    Cost p (n-gain p u v) (Q^p*(B-row p r u v Y Q G (z0 p) (lowU p) (X 1))) := by
  apply correction_right hu hu' hv hY hQ hL (hG.pow _) hc hbudget
  · intro hz
    rw [lastDigit_zero hz,mul_zero]
  · intro hf
    have hh := Nat.sub_pos_of_lt (hw hf)
    let e := 2*p-r*u-1
    have he : 2*p-r*u=e+1 := by unfold e; omega
    have ht := lastDigit_right hv hf (cost_z (k := k) _) (cost_lowU _) (cost_one _)
      (by rw [lowU,add_sub_cancel_left])
    have hd := error_times hv (hG.pow e) hQ hE ht
    rw [show (q+p)*(2*p-r*u)=(q+p)*e+(q+p) by rw [he,Nat.mul_succ],
      show G^(2*p-r*u)=G^e*G by rw [he,pow_succ]]
    exact hd
  · rw [sub_add_cancel,← pow_mul,← pow_add,Nat.sub_add_cancel hr]
    exact hB

variable [CharP k p] [Infinite k]

lemma first_right (hu : cDigit p ≤ u) (hu' : u < p) (hv : v < p) :
    Cost p (4*p^2-gain p u v) (firstRight p u v : MP k) := by
  have he := congrArg (fun t => (2*p+p)*t) (Nat.sub_add_cancel (by omega : 2*u ≤ 2*p))
  apply cancel_first (n := 6*p^2-gain p u v) _ (by have := gain_le hu' hv; omega)
  apply row_right hu hu' hv (Cost.one p) (lowU_pow p)
    (cost_inv_two.mono (by omega)) gap_first_L (by omega) (by omega) (by intro; omega)
    gap_first_ratio _ first_compare
  nlinarith only [he]

lemma mid_right (hu : cDigit p ≤ u) (hu' : u < p) (hv : v < p) (hr : 3*u ≤ 2*p) :
    Cost p (3*p^2-gain p u v) (midRight p u v : MP k) := by
  have he := congrArg (fun t => (p+p)*t) (Nat.sub_add_cancel hr)
  apply cancel_middle (n := 4*p^2-gain p u v) _ (by have := gain_le hu' hv; omega)
  apply row_right hu hu' hv cost_inv_two (lowX_pow p)
    ((cost_rightW _).mono (by omega)) gap_center_L (by omega) hr (mid_pos hv hr)
    (gap_center_ratio _) _ center_compare
  nlinarith only [he]

end ABCHeight.WittArc.Pent
