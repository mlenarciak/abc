module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   Changes implement a three-system count at half-unit logarithmic scale.
   The cited upstream modules remain unchanged. -/

public import JointCodes
public import OAI.NumberTheory.ABC.Count.Main
import all JointBudget
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Encoding
import all OAI.NumberTheory.ABC.Count.Recipe
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt MvPolynomial Finset

section

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R : Type*} [CommRing R] {f : WP (Fin 2) s R} {ε D L : ℝ}

@[expose] public def Meets (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) (goalWt ε D) f ∧ ∀ e : ℕ, 0 < e →
    Low xBase (goalBase ε D e) (powX p e f)

variable [CharP R p]

lemma meetsOfVanish (_hε : 0 < ε) (_hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e m, Bad p ε D L e m → (powX p e f).coeff m = 0) :
    Meets p ε D f := by
  have hok (e) (he : 0 < e) (m) (hm : m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < goalWt ε D
        else e * goalWt ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0, 0):ℝ) < goalBase ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he, homog_pow hd e m hm, energy_pow henergy e m hm, hbad⟩)
  have hx : Low (xWt p) (goalWt ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx, fun e he m hm => ?_⟩
  change goalBase ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simp [goalBase]
  · have := hok e he m hm
    rw [ite_eq_right he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm, hbad⟩

end

section

variable {s p D : ℕ} [NeZero s] {ε : ℝ}

lemma pack (hp : 2 ≤ p) (hs : 10^10 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (hsize : 100 ≤ ε*s) (heq : ε * H s = 1/2 - 2.21*ε)
    (hD : s^3 * p^(s-1) ≤ D) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Finset (ℕ × Exps s)),
      (3:ℝ) * B.card < U.card ∧
      (∀ m ∈ U, Input p D L m) ∧
      (∀ e m, Bad p ε D L e m ↔ (e, m) ∈ B) := by
  have hs0 : 1600 ≤ s := by omega
  have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround : 100000 * (s * (p:ℝ)^(s-1)) ≤ ε * D := by
    have hDr : (s:ℝ)^3 * (p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    have hs100 : (1000:ℝ) ≤ s := by exact_mod_cast le_trans (by decide : 1000 ≤ 1600) hs0
    linear_combination ((s:ℝ)^2 * (p:ℝ)^(s-1)) * hsize + ε * hDr +
      (100 * s * (p:ℝ)^(s-1)) * hs100
  have hbig : 100000 ≤ ε * D := by
    have hs10 : (10:ℝ) ≤ s := by exact_mod_cast le_trans (by decide : 10 ≤ 1600) hs0
    have h10 := hs10.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp' (n:=s-1)))
    linarith only [h10, hround]
  have hED : ε * D ≤ (D:ℝ) := by linarith only [mul_le_mul_of_nonneg_right hε' hD'.le, hD']
  have hRH : ε*D * H s = D/2 - 2.21*(ε*D) := by linear_combination (D:ℝ) * heq
  obtain ⟨L, h, hg⟩ := sublevel hp (mul_pos hε hD') hED hs hRH hround hbig (cap p s D (ε*D))
    (le_max_left ..)
  obtain ⟨U, hU, huc⟩ := inputs_clipped p s D L
  obtain ⟨B, hB, hbc⟩ := violations (show 0 < p by omega) h hbig
  refine ⟨L, U, B, ?_, hU, hB⟩
  rw [sum_sub_distrib, ← mul_sum] at hg
  linear_combination 3 * hbc + huc + hg

end

/-- Three independent coordinate systems, uniform in the exact homogeneous degree. -/
theorem count {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type}
    [Field K] [CharP K p] {ε D : ℝ} (hD : D = T * (p:ℝ)^(s-1))
    (hsize : 100 ≤ ε*s) (heq : ε * H s = 1/2 - 2.21*ε) (hs : 10^10 ≤ s) (hT : s^3 ≤ T)
    (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K)) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Meets p ε D (pull (c i) f) := by
  let d := T * p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d, hD]
  rw [hDd]
  have hd : s^3 * p^(s-1) ≤ d := Nat.mul_le_mul_right _ hT
  obtain ⟨L, U, B, hcard, hU, hB⟩ :=
    pack (Fact.out (p := p.Prime)).two_le hs hε hε' hsize heq hd
  have h : Fintype.card (Fin 3 × B) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact_mod_cast hcard
  let ℓ : Fin 3 × B → WP (Fin 2) s K →ₗ[K] K := fun (i, q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := solve h ℓ
  refine ⟨f, hf, fun m hm => (hU m (hsupp hm)).1, fun i => ?_⟩
  apply meetsOfVanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull (c i) (fun m hm => (hU m (hsupp hm)).1)
  · exact energy_pull (c i) (fun m hm => (hU m (hsupp hm)).2)
  · exact fun e m hbad => hkill (i, ⟨(e,m), (hB e m).mp hbad⟩)

end OAI.NumberTheory.ABC.Count.Joint
