module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import WideForm
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
public import OAI.NumberTheory.ABC.Effective.Rational.Certificates
import all OAI.NumberTheory.ABC.Effective.Rational.Certificates
import all OAI.NumberTheory.ABC.Rational.Agreement
import all OAI.NumberTheory.ABC.Rational.Residual
import all OAI.NumberTheory.ABC.Rational.ResidualBounds
import LinearCertificate
import OAI.NumberTheory.ABC.Vanishing.Stability
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.ABC.Residual.Budget

/-!
The altered allowance covers the degree bound before substituting the
smaller quota. Neither the common jet nor the residual polynomial changes.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

open ABC.Witt ABC.Vanishing ABC.Count ABC.Effective.Line
open ABC.Rational ABC.Rational.Representatives ABC.Residual
open ABC.Effective.Rational MvPolynomial Filter

section
variable {p s T E : ℕ} {ε L δ ρ : ℝ} {σ : Type}

private lemma powers_bound (h : ε * T + s * (L + ρ * T) ≤ 2 * δ * T) (i : Fin E) :
    let P := (p : ℝ) ^ (s - 1)
    let D := T * P
    (powers p s δ T i : ℝ) ≤
      max 0 (((((powIdx i : ℝ) - 1)/2 - ε * powIdx i) * D -
        powIdx i * (s : ℝ) * (L * P)) - (powIdx i * (s : ℝ)) * (ρ * D)) := by
  intro P D
  unfold powers quota
  let rate := ((powIdx i : ℝ) - 1)/2 - 2 * δ * powIdx i
  by_cases hrate : 0 ≤ T * rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ P * (T * rate) := mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by unfold P; positivity)
      _ ≤ _ := by
        have hP : 0 ≤ P := by unfold P; positivity
        unfold rate D
        linear_combination P * powIdx i * h
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one), mul_zero, Nat.cast_zero]
    exact le_max_left _ _

private lemma jets [Fact p.Prime] [NeZero s]
    (F : Form σ E) (hp : E < p) (h : ε * T + s * (L + ρ * T) ≤ 2 * δ * T)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : Loss p ε (T * (p : ℝ) ^ (s-1)) (L * (p : ℝ) ^ (s-1)) fromDir f)
    (ℓ : Fin 3) (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota δ T i) * rep F δ ρ T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota δ T i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s δ T i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, rep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract ABC.Vanishing.stability powIdx_pos less
    (fun i => (hf ℓ).2 _ (powIdx_pos i) (less i)) (powers_bound h)

/-- A line certificate with an explicit directional loss in top-slot units. -/
def Witness (s T : ℕ) [NeZero s] (ε L : ℝ) : Prop :=
    ∀ᶠ p in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1) →
        ∀ x y : ABC.Witt.W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ g, Deg (wt p) (T * (p : ℝ) ^ (s-1)) g ∧
          Loss p ε (T * (p : ℝ) ^ (s-1)) (L * (p : ℝ) ^ (s-1)) c g ∧
          waeval ![x,y] g ≠ 0

end

namespace Wide
variable {p s T E : ℕ} {ε L δ ρ w : ℝ} {σ : Type}

private lemma degree [Fact p.Prime] [NeZero s] {f : WP (Fin 2) s (ZMod p)}
    (F : Form σ E) (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1 / 2) (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - w) * (T * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) (((pad F w δ).mu δ ℓ * T - ∑ i, (quota δ T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (rep F δ ρ T f ℓ) := by
  refine Deg.mono (d := (F.mu w ℓ * T - ∑ i, (quota δ T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) ?_ ?_
  · unfold rep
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
  · gcongr; exact all F hd hdw hw ℓ

/-- The powers and archimedean budgets require different fractions of ε. -/
theorem certify {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι] [NeZero s]
    (hn : Witness s T ε L) (hs : 3 ≤ s)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hbase : ε * T + s * (L + ρ * T) ≤ 2 * δ * T)
    (hwt : ε / 4 * T + L ≤ w * T)
    (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1 / 2)
    (F : Form σ E) (z : ι → σ → ℤ) (hz : ∀ i, IsLabel F (z i))
    (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (target : ι),
      HasCert
        (fun i j => (z i j : W p s (ZMod p)))
        (fun i ℓ => ((pad F w δ).S δ T (⌊ρ * T⌋₊) (z i) ℓ).map Int.cast)
        0 target (((s : ℝ) + 3) * (T * (p : ℝ) ^ (s - 1)))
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
  have hres : HasResidual p s (pad F w δ) δ ρ T z i := by
    refine ⟨common F f, ?_, fun ℓ => ?_⟩
    · rw [common_eval]
      exact hhit
    · have hdeg := deg_pull (p := p) (fromDir ℓ) hdeg0
      refine ⟨rep F δ ρ T f ℓ, degree F hd hdw hw ℓ hdeg ((hf ℓ).1.mono ?_),
        energy_rep F ℓ hdeg, fun j => jets F hp hbase hf ℓ _ (low_inc F ℓ _ (hz j).1)⟩
      linear_combination (p : ℝ) ^ (s - 1) * hwt
  exact DigitTransport.linear_split hres hs hρ hρ' haxis

end Wide
end ABCHeight.Sharp
