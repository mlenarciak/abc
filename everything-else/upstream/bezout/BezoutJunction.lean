module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0. -/
public import BezoutIdentity
public import BezoutBudget
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import all OAI.NumberTheory.ABC.Rational.Agreement
import all OAI.NumberTheory.ABC.Rational.ResidualBounds
import OAI.NumberTheory.ABC.Rational.Split
import OAI.NumberTheory.ABC.Witt.Expand
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ABCHeight.Units
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open ABC.Witt ABC.Vanishing ABC.Count ABC.Effective.Line
open ABC.Rational MvPolynomial
open ABC.Rational.Representatives (digitW powers base_digitW_pow deg_digitW deg_a energy_digitW)

variable {p s k T U E : ℕ} {ε L δ ρ : ℝ} {σ : Type}

theorem powers_bound (hU : (U:ℝ) ≤ ε * T)
    (h : s * L ≤ 2 * δ * U) (i : Fin E) :
    let P := (p : ℝ) ^ (s - 1)
    let D := T * P
    (powers p s δ U i : ℝ) ≤
      max 0 (((((powIdx i : ℝ) - 1)/2 - 0 * powIdx i) * (ε * D) -
        powIdx i * (s : ℝ) * (L * P))) := by
  intro P D
  unfold powers quota
  let rate := ((powIdx i : ℝ) - 1)/2 - 2 * δ * powIdx i
  by_cases hrate : 0 ≤ U * rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ P * (U * rate) := mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by unfold P; positivity)
      _ ≤ _ := by
        have hP : 0 ≤ P := by unfold P; positivity
        unfold rate D
        have hi : 0 ≤ (powIdx i : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (powIdx_pos i))
        linear_combination P * powIdx i * h + P * ((powIdx i:ℝ)-1) / 2 * hU
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one), mul_zero, Nat.cast_zero]
    exact le_max_left _ _

variable [Fact p.Prime] (F : Form σ E) (u v l : MvPolynomial σ ℤ)

theorem deg_err (hu : u.totalDegree ≤ k+1) (hv : v.totalDegree ≤ k+1)
    (hl : l.totalDegree ≤ 1) (i : Fin 3) :
    Deg 1 ((F.K:ℝ) + k + 1) (err F.a u v l i) := by
  have hud := (deg_one_nat_iff _).mpr hu
  have hvd := (deg_one_nat_iff _).mpr hv
  have hld := (deg_one_nat_iff _).mpr hl
  have h : Deg 1 (↑(k+1:ℕ)) (![u,v,0] i) := by
    fin_cases i
    · exact hud
    · exact hvd
    · exact Deg.zero
  rw [show (F.K:ℝ) + k + 1 = ↑(k+1:ℕ) + (F.K:ℝ) by push_cast; ring]
  exact ((Deg.add (hud.mul (deg_a F 0)) (hvd.mul (deg_a F 1))).sub
    (hld.mono (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) F.K]))).sub
      (h.mul (((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)))

theorem deg_entries (hu : u.totalDegree ≤ k+1) (hv : v.totalDegree ≤ k+1)
    (hl : l.totalDegree ≤ 1) (ℓ : Fin 3) (i : Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j : ℝ)) F.K 1 (fun _ => (F.K:ℝ)+k+1) i)
      (entries F u v l p s ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_a F _)
  · exact deg_digitW (by simpa [Var.assign] using (deg_one_nat_iff _).mpr hl)
  · exact deg_digitW (deg_err F u v l hu hv hl _)

theorem energy_entries (ℓ : Fin 3) (i : Var (Fin E)) :
    WEnergy (energy p) (entries F u v l p s ℓ i) := by
  cases i <;> exact energy_digitW _

variable [NeZero s]

def representative (δ ρ : ℝ) (U T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) : WP σ s (ZMod p) :=
  waeval (entries F u v l p s ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s δ U)
      (pull (p := p) (fromDir ℓ) f))

theorem jets (hp : E < p) (hU : (U:ℝ) ≤ ε * T)
    (h : s * L ≤ 2 * δ * U)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : Loss p 0 (ε * (T * (p : ℝ) ^ (s-1))) (L * (p : ℝ) ^ (s-1)) fromDir f)
    (ℓ : Fin 3) (z : σ → ℤ)
    (hz : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2))
    (hl : eval z l = eval z (u*F.a 0 + v*F.a 1)) :
    Jet (fun i => (z i : W p s (ZMod p))) (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F u v l f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota δ U i) * representative F u v l δ ρ U T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota δ U i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s δ U i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted F u v l f ℓ, representative, entries]
  refine jet_substitute ?_ _ _ _ _ (correction_low F u v l z hz hl ℓ)
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract powIdx_pos less
    (fun i => (hf ℓ).2 _ (powIdx_pos i) (less i)) (powers_bound hU h)

#print axioms jets
end ABCHeight.Units
