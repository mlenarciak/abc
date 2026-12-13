module

public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import Mathlib.Tactic.GCongr

/-!
A lower bound for the cost of the last step within the published
Funded interface, retaining its universal node and sample budget.
This is a fact about the certificate format alone.
-/
namespace OAI.NumberTheory.ABC.DigitTransport

open Transport.Expansion Real

/-- The two prices in a Funded certificate have a common lower bound
on their product. The worst allowed real node and sample
counts suffice, even when the actual transport is much sparser. -/
public theorem funded_product {s a C σ h ℓ : ℝ} (hs : 0 < s) (ha : 0 < a)
    (F : Funded s a C σ h ℓ) :
    2400 * s^5 * C * exp (2*s^2) / a ≤ h * ℓ := by
  let W := exp (s^2)
  let m := 12*s^2/σ^2
  have hc : 0 < C := (pow_pos hs _).trans_le F.scale
  have sp := F.pos
  have wp : 0 < W := exp_pos _
  have mp : 0 < m := by unfold m; positivity
  have hl : 2*C ≤ log (2 + m + exp (2*C)) := by
    rw [le_log_iff_exp_le (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have pay : W * (10*m*σ*(2*C)) ≤ h := by
    have H := F.height (N:=W) (q:=1) (m:=m) (ν:=σ) wp.le le_rfl
      zero_le_one mp.le sp.le le_rfl (by rw [mul_one])
    rw [one_mul] at H
    exact le_trans (by unfold charge; gcongr) H
  have leak : W * (10 * s^3 * σ / a) ≤ ℓ := by
    have H := F.leakage (N:=W) wp.le le_rfl
    have st : 0 < strip s C := exp_pos _
    unfold fee at H
    linarith only [H, st, mul_pos wp st]
  calc
    _ = W * (10*m*σ*(2*C)) * (W * (10*s^3*σ/a)) := by
      unfold W m
      rw [two_mul (s^2),exp_add]
      field_simp
      ring
    _ ≤ _ := mul_le_mul pay leak (by positivity) (le_trans (by positivity) pay)

/-- For a final step whose previous box has size at least 5H/k, the
target cost and leakage limits force an exponential digit parameter.
Here a = s⁻⁵, ζ = s⁻¹, and T = nq/(12000s). -/
public theorem target_floor {s C σ h ℓ k H E : ℝ} (hs : 0 < s)
    (hk : 0 < k) (hH : 0 < H) (far : 5 * H / k ≤ C)
    (F : Funded s (1/s^5) C σ h ℓ)
    (pay : h ≤ H/(576000*s^2)) (leak : ℓ ≤ exp (-E)/7) :
    48384000000 * s^12 * exp (E + 2*s^2) ≤ k := by
  have hp := funded_product hs (by positivity) F
  have ell : 0 ≤ ℓ := by
    have H' := F.leakage (N:=0) le_rfl (exp_pos _).le
    rw [zero_mul,zero_add] at H'
    exact (show 0 ≤ strip s C from (exp_pos _).le).trans H'
  have ratio : 2400*s^5*(5*H/k)*exp (2*s^2)/(1/s^5) ≤ H/(576000*s^2)*(exp (-E)/7) := by
    refine le_trans ?_ (hp.trans (mul_le_mul pay leak ell (by positivity)))
    gcongr
  rw [exp_neg] at ratio
  rw [exp_add]
  field_simp at ratio
  rw [mul_comm (s^2) 2] at ratio
  linarith only [ratio]

end OAI.NumberTheory.ABC.DigitTransport

#print axioms OAI.NumberTheory.ABC.DigitTransport.target_floor
