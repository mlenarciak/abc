module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import ShiftForm
public import ShiftedSplit
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
public import OAI.NumberTheory.ABC.Effective.Rational.Certificates
import all OAI.NumberTheory.ABC.Effective.Rational.Certificates
import all OAI.NumberTheory.ABC.Rational.Agreement
import all OAI.NumberTheory.ABC.Rational.Residual
import all OAI.NumberTheory.ABC.Rational.ResidualBounds
import OAI.NumberTheory.ABC.Rational.Split
import OAI.NumberTheory.ABC.Vanishing.Stability
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.ABC.Residual.Budget

/-!
The altered allowance covers the degree bound before substituting the
smaller quota. Neither the common jet nor the residual polynomial changes.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Shift

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

open ABC.Witt ABC.Vanishing ABC.Count ABC.Effective.Line
open ABC.Rational ABC.Rational.Representatives ABC.Residual
open ABC.Effective.Rational MvPolynomial Filter

section
variable {p s T U E : ℕ} {ε L δ ρ : ℝ} {σ : Type}

private def scaledRep [Fact p.Prime] [NeZero s] (F : Form σ E) (δ ρ : ℝ) (U T : ℕ)
    (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) : WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s δ U)
      (pull (p := p) (fromDir ℓ) f))

private lemma powers_bound (hU : (U:ℝ) ≤ ε * T)
    (h : s * (L + ρ * T) ≤ 2 * δ * U) (i : Fin E) :
    let P := (p : ℝ) ^ (s - 1)
    let D := T * P
    (powers p s δ U i : ℝ) ≤
      max 0 (((((powIdx i : ℝ) - 1)/2 - 0 * powIdx i) * (ε * D) -
        powIdx i * (s : ℝ) * (L * P)) - (powIdx i * (s : ℝ)) * (ρ * D)) := by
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

private lemma jets [Fact p.Prime] [NeZero s]
    (F : Form σ E) (hp : E < p) (hU : (U:ℝ) ≤ ε * T)
    (h : s * (L + ρ * T) ≤ 2 * δ * U)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : Loss p 0 (ε * (T * (p : ℝ) ^ (s-1))) (L * (p : ℝ) ^ (s-1)) fromDir f)
    (ℓ : Fin 3) (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota δ U i) * scaledRep F δ ρ U T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota δ U i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s δ U i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, scaledRep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract ABC.Vanishing.stability powIdx_pos less
    (fun i => (hf ℓ).2 _ (powIdx_pos i) (less i)) (powers_bound hU h)

/-- A line certificate with an explicit directional loss in top-slot units. -/
def Witness (s T : ℕ) [NeZero s] (ε L : ℝ) : Prop :=
    ∀ᶠ p in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1) →
        ∀ x y : ABC.Witt.W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ g, Deg (wt p) (T * (p : ℝ) ^ (s-1)) g ∧
          Loss p 0 (ε * (T * (p : ℝ) ^ (s-1))) (L * (p : ℝ) ^ (s-1)) c g ∧
          waeval ![x,y] g ≠ 0

end

namespace Wide
variable {p s T U E : ℕ} {ε L δ ρ w κ : ℝ} {σ : Type}

private lemma degree [Fact p.Prime] [NeZero s] {f : WP (Fin 2) s (ZMod p)}
    (F : Form σ E) (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1 / 2)
    (hc : (w-δ)*U = T - (U:ℝ)) (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - δ) * (U * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) (((pad F w δ).mu δ ℓ * U - ∑ i, (quota δ U i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (scaledRep F δ ρ U T f ℓ) := by
  refine Deg.mono (d := (F.mu δ ℓ * U + (F.K:ℝ)*(T-(U:ℝ)) - ∑ i, (quota δ U i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) ?_ ?_
  · unfold scaledRep
    refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
    refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
      (k_le_rate F ℓ) _ _) ?_
    apply le_of_eq
    conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [powers, Nat.cast_mul, Nat.cast_pow]
      ring
  · have hcov := mul_le_mul_of_nonneg_right (cover F hd hdw hw ℓ) (Nat.cast_nonneg (α:=ℝ) U)
    gcongr
    linear_combination hcov - (F.K:ℝ) * hc

/-- The powers and archimedean budgets require different fractions of ε. -/
theorem certify {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι] [NeZero s]
    (hn : Witness s T ε L) (hκ : (s:ℝ)+3 ≤ κ)
    (hJU : ⌊ρ * (T:ℝ)⌋₊ ≤ U) (hc : (w-δ)*U = T - (U:ℝ))
    (hρ' : ρ ≤ 1)
    (hU : (U:ℝ) ≤ ε * T) (hbase : s * (L + ρ * T) ≤ 2 * δ * U)
    (hwt : L ≤ δ * U)
    (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1 / 2)
    (F : Form σ E) (z : ι → σ → ℤ) (hz : ∀ i, IsLabel F (z i))
    (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : ι),
      HasCert
        (fun i j => (z i j : W p s (ZMod p)))
        (fun i ℓ => ((pad F w δ).S δ U (⌊ρ * T⌋₊) (z i) ℓ).map Int.cast)
        0 target (κ * (T * (p : ℝ) ^ (s - 1)))
        (ρ * (T * (p : ℝ) ^ (s - 1))) := by
  let v i ℓ := eval (z i) (F.a ℓ)
  have hu : ∀ᶠ p : ℕ in atTop, ∀ i ℓ, (v i ℓ : ZMod p) ≠ 0 :=
    eventually_all.mpr fun i =>
      eventually_all.mpr fun ℓ => eventual_nonzero ((hz i).2 ℓ)
  filter_upwards [eventually_gt_atTop E, hn, hu] with p hp haux hne
  intro inst i
  obtain ⟨f, hdeg0, hf, hhit⟩ := haux fromDir fromDir_rightInverse
    (v i 0 : W p s (ZMod p)) (v i 1)
    (by rw [map_intCast]; exact hne i 1)
    (direction_ne (v i) (hz i).1 (hne i))
  have hres : ShiftedResidual p s (pad F w δ) δ ρ U T z i := by
    refine ⟨common F f, ?_, fun ℓ => ?_⟩
    · rw [common_eval]
      exact hhit
    · have hdeg := deg_pull (p := p) (fromDir ℓ) hdeg0
      refine ⟨scaledRep F δ ρ U T f ℓ, degree F hd hdw hw hc ℓ hdeg ((hf ℓ).1.mono ?_),
        ?_, fun j => jets F hp hU hbase hf ℓ _ (low_inc F ℓ _ (hz j).1)⟩
      · linear_combination (p : ℝ) ^ (s - 1) * hwt + (p : ℝ) ^ (s - 1) / 2 * hU
      · unfold scaledRep
        exact (deg_residual_energy hdeg.to_energy _ _).waeval_energy (energy_inputs F ℓ)
  exact shiftedSplit hres hJU hκ hρ' haxis

end Wide
end ABCHeight.Shift
