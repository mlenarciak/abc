import Mathlib.Tactic

/-!
Numerical lemmas for the mixed valuations in Note 98.
The real weights can vary with every input. An incidence entry records whether
a prime has reached a given positive level of the relevant valuation ratio.
-/

namespace MovingJetMass

open Finset

variable {Q I : Type*}

def loadAt (P : Finset Q) (w : Q → ℝ) (b : Q → I → ℝ) (i : I) : ℝ :=
  ∑ p ∈ P, w p * b p i

noncomputable def share (T : Finset I) (d A : I → ℝ) (b : Q → I → ℝ) (p : Q) : ℝ :=
  (∑ i ∈ T, d i * A i * b p i) / 2

noncomputable def barrier (T : Finset I) (d A : I → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ T, d i * max (A i / 2 - x) 0

def mass (T : Finset I) (d A : I → ℝ) : ℝ :=
  ∑ i ∈ T, d i * A i ^ 2

/-- Layer expansion for the ordered pair sum, including diagonal terms. -/
theorem mass_eq (P : Finset Q) (T : Finset I) (w : Q → ℝ)
    (b : Q → I → ℝ) (d r : I → ℝ) (ρ : Q → ℝ)
    (hl : ∀ p ∈ P, ∀ q ∈ P, min (ρ p) (ρ q) =
      ∑ i ∈ T, d i * b p i * b q i)
    (hr : ∀ i ∈ T, r i = loadAt P w b i) :
    (∑ p ∈ P, ∑ q ∈ P, w p * w q * min (ρ p) (ρ q)) = mass T d r := by
  calc
    _ = ∑ p ∈ P, ∑ i ∈ T, ∑ q ∈ P, d i * (w p * b p i) * (w q * b q i) := by
      refine sum_congr rfl fun p hp => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [hl p hp q hq, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      simp_rw [← mul_sum]
      rw [hr i hi, loadAt, ← sum_mul, ← mul_sum]
      ring

theorem share_eq (P : Finset Q) (T : Finset I) (w : Q → ℝ)
    (b : Q → I → ℝ) (d : I → ℝ) :
    (∑ p ∈ P, w p * share T d (loadAt P w b) b p) =
      mass T d (loadAt P w b) / 2 := by
  simp_rw [share, ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ p ∈ P, d i * loadAt P w b i * (w p * b p i) :=
      sum_congr rfl fun p _ => by ring
    _ = _ := by rw [← mul_sum, loadAt]; ring

theorem barrier_ge (T : Finset I) (d A : I → ℝ) (b : Q → I → ℝ)
    (x : ℝ) (p : Q) (hd : ∀ i ∈ T, 0 ≤ d i)
    (hb : ∀ i ∈ T, b p i ∈ Set.Icc (0:ℝ) 1) :
    share T d A b p ≤ barrier T d A x + (∑ i ∈ T, d i * b p i) * x := by
  rw [share, barrier, sum_mul, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mul_le_mul_of_nonneg_left (le_max_left (A i / 2 - x) 0) (hb i hi).1
  have t := mul_le_mul_of_nonneg_right (hb i hi).2 (le_max_right (A i / 2 - x) 0)
  rw [one_mul] at t
  linarith only [mul_le_mul_of_nonneg_left (h.trans t) (hd i hi)]

#print axioms mass_eq
#print axioms share_eq
#print axioms barrier_ge

private theorem tent_step (A t : ℝ) (D : ℝ) (hD : 0 < D) :
    2 * max (A - (t+1)/D) 0 +
      D * (max (A - (t+1)/D) 0)^2 ≤ D * (max (A - t/D) 0)^2 := by
  by_cases hx : A - (t+1)/D ≤ 0
  · rw [max_eq_right hx,zero_pow (by decide : 2 ≠ 0), mul_zero,mul_zero,add_zero]
    exact mul_nonneg hD.le (sq_nonneg _)
  have he : A - t/D = (A - (t+1)/D) + 1/D := by ring
  have hv : 0 ≤ A - t/D := by
    rw [he]
    exact add_nonneg (by linarith) (by positivity)
  rw [max_eq_left (le_of_not_ge hx),max_eq_left hv,he]
  have h : 0 < 1 / D := by positivity
  have h' : D*(1/D)=1 := by field_simp
  nlinarith only [congrArg (fun z : ℝ => z*(A-(t+1)/D)) h',
    congrArg (fun z : ℝ => z*(1/D)) h', h]

private theorem tent_bound (A D : ℝ) (hD : 0 < D) (n : ℕ) :
    (∑ i ∈ range n, max (A - (i:ℝ)/D) 0) +
       D * (max (A - (n:ℝ)/D) 0)^2 / 2 + max (A - (n:ℝ)/D) 0 ≤
        max A 0 + D*(max A 0)^2 / 2 := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih,tent_step A n D hD]

/-- A uniform grid bound, independent of the number and spacing of the levels. -/
theorem grid_bound (T : Finset I) (d A : I → ℝ) (D : ℝ) (n : ℕ)
    (hD : 0 < D) (hd : ∀ i ∈ T, 0 ≤ d i) (hA : ∀ i ∈ T, 0 ≤ A i) :
    (∑ i ∈ range n, barrier T d A ((i:ℝ)/D)) ≤
       barrier T d A 0 + D * mass T d A / 8 := by
  unfold barrier mass
  rw [sum_comm, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum,sub_zero,max_eq_left (by linarith [hA i hi] : 0 ≤ A i / 2)]
  have h := tent_bound (A i/2) D hD n
  rw [max_eq_left (by linarith [hA i hi] : 0 ≤ A i / 2)] at h
  have h1 := mul_nonneg hD.le (sq_nonneg (max (A i/2 - (n:ℝ)/D) 0))
  linarith only [mul_le_mul_of_nonneg_left h (hd i hi),mul_nonneg (hd i hi) h1,
    mul_nonneg (hd i hi) (le_max_right (A i/2 - (n:ℝ)/D) 0)]

#print axioms grid_bound

/-- A common power in two factorizations contributes its entire log square. -/
theorem gcd_square (P : Finset Q) (w u v : Q → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hu : ∀ p ∈ P, w p ≤ u p) (hv : ∀ p ∈ P, w p ≤ v p) :
    (∑ p ∈ P, w p) ^ 2 ≤ ∑ p ∈ P, ∑ q ∈ P, min (u p * v q) (u q * v p) := by
  rw [sq, sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum]
  refine sum_le_sum fun q hq => le_min ?_ ?_
  · exact mul_le_mul (hu p hp) (hv q hq) (hw q hq) ((hw p hp).trans (hu p hp))
  · rw [mul_comm (w p)]
    exact mul_le_mul (hu q hq) (hv p hp) (hw p hp) ((hw q hq).trans (hu q hq))

theorem common_local (h r m a : ℕ) (hc : min a m = min (2*r) m) :
    min (2*h + m) (min (2*h + 2*r) (2*h + a)) =
        2*h + min a m ∧
    (min a m % 2 = 1 → min a m + 1 ≤ 2*r) := by omega

theorem norm_id {U c a h r : ℤ} (ha : a = U*c-h*r) :
    a^2 - 2*U*a*c - c^2 = (h*r)^2 - (U^2+1)*c^2 := by rw [ha]; ring

/-- All three valuations at a common prime. The first and third expansions
use i, while the second uses half the row index. -/
theorem threshold {A b ρ D σ Δ z x : ℝ} (hb : b = A*ρ)
    (hA : 0 ≤ A)
    (h : D*(σ+Δ) ≤ z+ρ*x) :
    A*D*(σ+Δ) ≤ A*z+b*x := by
  rw [hb]
  linarith only [mul_le_mul_of_nonneg_left h hA]

theorem log_transfer {T E M σ : ℝ}
    (hupper : T ≤ (2*σ - 1) + E) (hlower : σ^2+M ≤ T) :
    (1-σ)^2+M ≤ E := by linarith

#print axioms gcd_square
#print axioms common_local
#print axioms norm_id
#print axioms threshold
#print axioms log_transfer

/-- Limiting form of (3) after removing the full common gcd. -/
theorem exterior_root {t x e : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e) (hex : e ≤ x)
    (hf : (t+x)^2 ≤ 4*e) :
    (1 - Real.sqrt (1-t))^2 ≤ e := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht1)
  have h0 := Real.sqrt_nonneg (1-t)
  have h1 : (t+e)^2 ≤ 4*e := (pow_le_pow_left₀ (by linarith : 0 ≤ t+e)
    (show t+e ≤ t+x by linarith) 2).trans hf
  by_contra! h
  have hx : 2*Real.sqrt (1-t) < 2-t-e := by linarith only [hs,h]
  nlinarith only [h1,hs,sq_lt_sq' (show -(2-t-e) < 2*Real.sqrt (1-t) by linarith) hx]

theorem squarefree_root {t x e : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e) (hex : e ≤ x)
    (hf : t^2+x^2 ≤ 2*e) :
    1 - Real.sqrt (1-t^2) ≤ e := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith)
  have h0 := Real.sqrt_nonneg (1-t^2)
  have h1 : t^2+e^2 ≤ 2*e := by nlinarith
  by_contra! h
  have hx : Real.sqrt (1-t^2) < 1-e := by linarith
  nlinarith only [h1,hs,sq_lt_sq' (show -(1-e) < Real.sqrt (1-t^2) by linarith) hx]

theorem middle_power {f t w : ℝ}
    (hf : (t-w/2)^2 + w^2/4 ≤ f/4) :
    2*t^2 + 2*(t-w)^2 ≤ f := by linarith

#print axioms exterior_root
#print axioms squarefree_root
#print axioms middle_power
end MovingJetMass
