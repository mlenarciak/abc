module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   A certificate translated after correcting all three factors simultaneously. -/
public import BezoutJunction
public import ShiftCert
import all OAI.NumberTheory.ABC.Effective.Rational.Certificates
import all OAI.NumberTheory.ABC.Rational.Agreement
import all OAI.NumberTheory.ABC.Rational.ResidualBounds
import OAI.NumberTheory.ABC.Count.PullBounds
import OAI.NumberTheory.ABC.Witt.Expand
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ABCHeight.Units
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open ABC.Witt ABC.Vanishing ABC.Count ABC.Effective.Line
open ABC.Rational ABC.Effective.Rational MvPolynomial Filter
open ABC.Rational.Representatives (powers rate rate_le k_le_rate mu_eq)
open ABCHeight.Shift (Witness)
open ABCHeight.Shift.Wide (pad cover)

variable {p s k T U E : ℕ} {ε L δ ρ w κ : ℝ} {σ : Type}

private theorem degree [Fact p.Prime] [NeZero s] {f : WP (Fin 2) s (ZMod p)}
    (F : Form σ E) (u v l : MvPolynomial σ ℤ)
    (hu : u.totalDegree ≤ k+1) (hv : v.totalDegree ≤ k+1) (hl : l.totalDegree ≤ 1)
    (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1 / 2)
    (hc : (F.K:ℝ)*(T-(U:ℝ)) + (T:ℝ) + ((F.K:ℝ)+k)*ρ*T ≤ F.K*(w-δ)*U)
    (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - δ) * (U * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) (((pad F w δ).mu δ ℓ * U - ∑ i, (quota δ U i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (representative F u v l δ ρ U T f ℓ) := by
  refine Deg.mono (d := (F.mu δ ℓ * U + (F.K:ℝ)*(T-(U:ℝ)) + (T:ℝ) + ((F.K:ℝ)+k)*ρ*T -
         ∑ i, (quota δ U i : ℝ) * F.n ℓ i) * (p : ℝ) ^ (s - 1)) ?_ ?_
  · unfold representative
    refine Deg.waeval_scaled ?_ (deg_entries F u v l hu hv hl ℓ)
    refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) (by positivity)
       hf hf' (k_le_rate F ℓ) _ _) ?_
    apply le_of_eq
    conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [powers,Nat.cast_mul,Nat.cast_pow]
      ring
  · have hcov := mul_le_mul_of_nonneg_right (cover F hd hdw hw ℓ) (Nat.cast_nonneg (α:=ℝ) U)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linear_combination hcov + hc

theorem certify {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι] [NeZero s]
    (hn : Witness s T ε L) (hκ : (s:ℝ)+3 ≤ κ)
    (hJU : ⌊ρ * (T:ℝ)⌋₊ ≤ U) (hρ' : ρ ≤ 1)
    (hU : (U:ℝ) ≤ ε * T) (hbase : s * L ≤ 2 * δ * U)
    (hwt : L ≤ δ * U)
    (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1 / 2)
    (F : Form σ E) (u v l : MvPolynomial σ ℤ)
    (hu : u.totalDegree ≤ k+1) (hv : v.totalDegree ≤ k+1) (hl : l.totalDegree ≤ 1)
    (hc : (F.K:ℝ)*(T-(U:ℝ)) + (T:ℝ) + ((F.K:ℝ)+k)*ρ*T ≤ F.K*(w-δ)*U)
    (z : ι → σ → ℤ) (hz : ∀ i, IsLabel F (z i))
    (hl' : ∀ i, eval (z i) l = eval (z i) (u*F.a 0 + v*F.a 1))
    (hl0 : ∀ i, eval (z i) l ≠ 0)
    (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : ι),
      HasCert
        (fun i j => (z i j : W p s (ZMod p)))
        (fun i ℓ => ((pad F w δ).S δ U (⌊ρ * T⌋₊) (z i) ℓ).map Int.cast)
        0 target (κ * (T * (p : ℝ) ^ (s - 1)))
        (ρ * (T * (p : ℝ) ^ (s - 1))) := by
  let val i ℓ := eval (z i) (balanced F.a u v l ℓ)
  have he (i) : val i 0 + val i 1 = val i 2 := by
    unfold val
    rw [← map_add, identity]
  have hv0 (i ℓ) : val i ℓ ≠ 0 := by
    rw [show val i ℓ = _ from balanced_eval F u v l (z i) (hz i).1 (hl' i) ℓ]
    exact mul_ne_zero ((hz i).2 ℓ) (hl0 i)
  have hall : ∀ᶠ p : ℕ in atTop, ∀ i ℓ, (val i ℓ : ZMod p) ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun ℓ => eventual_nonzero (hv0 i ℓ)
  filter_upwards [eventually_gt_atTop E, hn, hall] with p hp haux hne
  intro inst i
  obtain ⟨f, hdeg0, hf, hhit⟩ := haux fromDir fromDir_rightInverse
    (val i 0 : W p s (ZMod p)) (val i 1)
    (by rw [map_intCast]; exact hne i 1)
    (direction_ne (val i) (he i) (hne i))
  have hres : ShiftedResidual p s (pad F w δ) δ ρ U T z i := by
    refine ⟨common F u v l f, ?_, fun ℓ => ?_⟩
    · rw [common_eval]
      exact hhit
    · have hdeg := deg_pull (p := p) (fromDir ℓ) hdeg0
      refine ⟨representative F u v l δ ρ U T f ℓ,
        degree F u v l hu hv hl hd hdw hw hc ℓ hdeg ((hf ℓ).1.mono ?_),
        ?_, fun j => jets F u v l hp hU hbase hf ℓ (z j) (hz j).1 (hl' j)⟩
      · linear_combination (p : ℝ) ^ (s - 1) * hwt + (p : ℝ) ^ (s - 1) / 2 * hU
      · unfold representative
        exact (deg_residual_energy hdeg.to_energy _ _).waeval_energy (energy_entries F u v l ℓ)
  exact shiftedSplit hres hJU hκ hρ' haxis

#print axioms certify
end ABCHeight.Units
