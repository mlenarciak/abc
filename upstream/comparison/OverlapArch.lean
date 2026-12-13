module

public import OverlapEnergy
import Mathlib.Tactic.LinearCombination

/-! Scale by the tangent slope at a prescribed mean log-error t. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio.Overlap

open Real Matrix Finset

structure Budget (r d : ℕ) (u t A B : ℝ) : Prop where
  pos : 0 < A
  nonneg : 0 ≤ B
  cap : B ≤ (r:ℝ)-d
  sum : A+B = r
  split : (r:ℝ)-d-B = A * exp (2*(t-u))

def intercept (r d : ℕ) (u t A B : ℝ) :=
  d*u + ((r:ℝ)-d-B)*t + r*log r - d*log A/2 - ((r:ℝ)-d)*log ((r:ℝ)-d)/2

variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} {u t e A B : ℝ}

theorem arch (X Y : Matrix n n ℂ) (hy : Y.rank ≤ d) (hd : d < Fintype.card n)
    (hx : X.det ≠ 0) (hX : ∀ i j, ‖X i j‖ ≤ exp u)
    (hR : ∀ i j, ‖(X-Y) i j‖ ≤ exp e)
    (h : Budget (Fintype.card n) d u t A B) :
    log ‖X.det‖ ≤ intercept (Fintype.card n) d u t A B + B*e := by
  let r := (Fintype.card n:ℝ)
  let q := r-d
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (by omega) hd)
  have hq : 0 < q := sub_pos.mpr (Nat.cast_lt.mpr hd)
  obtain ⟨O,S,hS,hO⟩ := choose_rotation Y hy hd.le
  let x := log A/2 - u
  let y := log q/2 - t - B/q*(e-t)
  have hxe : exp (2*x) = A * exp (-2*u) := by
    rw [show 2*x=log A + -2*u by unfold x; ring,exp_add,exp_log h.pos]
  have hye : exp (2*y) ≤ A * exp (-2*u) + B * exp (-2*e) :=
    tangent_exp hq h.nonneg h.cap h.split
  obtain ⟨hn,hs⟩ := scale_log O X hx S x y
  have hnr : 0 < Fintype.card n := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
  have henergy := energy_bound X Y S O hO hX hR h.pos.le h.nonneg hxe hye
  rw [h.sum] at henergy
  have hu := gram_log (by positivity) _ hn henergy
  rw [hs,hS,log_mul hr.ne' hr.ne'] at hu
  have hyq : q*y = q*(log q/2 - t) - B*(e-t) := by
    unfold y
    rw [mul_sub,← mul_assoc, mul_div_cancel₀ _ hq.ne']
  change 2*(log ‖X.det‖ + d*x + q*y) ≤ r*(log r+log r) at hu
  rw [hyq] at hu
  unfold x q r at hu
  unfold intercept
  linarith only [hu]

#print axioms arch
end ABCHeight.Ratio.Overlap
