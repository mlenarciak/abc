module

/- Adapted from the finite linear system in OpenAI's openai/math,
   revision 0a7d702, Apache-2.0. The number of tests and the required
   vanishing orders now vary with the direction. -/

public import AsymLine
public import AsymCodes
public import OAI.NumberTheory.ABC.Count.Main
import all OAI.NumberTheory.ABC.Count.Encoding
import all OAI.NumberTheory.ABC.Count.Recipe
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Asym

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count MvPolynomial Finset

section
variable {s p : ℕ} [Fact p.Prime] [NeZero s]
    {K : Type} [Field K] [CharP K p] {u D L : ℝ} {i : Fin 3}
    {f : WP (Fin 2) s K}

private lemma meets (hu : 0 < u) (hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e a, Bad i p u D L e a → (powX p e f).coeff a = 0) :
    Start p u D i f := by
  have hok (e) (he : 0 < e) (a) (ha : a ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) a < first i u D
        else e * first i u D ≤ Finsupp.weight (xWt p) a ∧
          (a (0,0):ℝ) < base i u D e) :=
    fun hbad => (mem_support_iff.mp ha) (h e a
      ⟨he,homog_pow hd e a ha,energy_pow henergy e a ha,hbad⟩)
  have hx : Low (xWt p) (first i u D) f := by
    intro a ha
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one a (by simpa using ha) (by simpa using hbad)
  refine ⟨hx,fun e he a ha => ?_⟩
  change base i u D e ≤ Finsupp.weight xBase a
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    unfold base
    apply mul_nonpos_of_nonpos_of_nonneg _ hD
    split <;> push_cast <;> linarith
  · have hh := hok e he a ha
    rw [ite_eq_right he'] at hh
    exact le_of_not_gt fun hbad => hh ⟨low_pow hx e a ha,hbad⟩

end

private lemma pack {p s D : ℕ} [NeZero s] {R u m : ℝ}
    (hp : 0 < p) (h : Params s p D R (u*D) m) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Fin 3 → Finset (ℕ × Exps s)),
      (∑ i, (B i).card) < U.card ∧
      (∀ a ∈ U, Input p D L a) ∧
      (∀ i e a, Bad i p u D L e a ↔ (e,a) ∈ B i) := by
  obtain ⟨L,hb,hg⟩ := budget hp h (cap p s D (u*D))
  obtain ⟨U,hU,huc⟩ := inputs p s D L
  choose B hB hbc using violations hp h hb
  refine ⟨L,U,B,?_,hU,hB⟩
  have hh := sum_le_sum (s:=univ) (fun i _ => hbc i)
  rw [sum_comm] at hh
  rw [sum_sub_distrib] at hg
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_sum]
  exact (hh.trans_lt (sub_pos.mp hg)).trans_le huc

/-- Two directions have weight threshold (1/2−u)D and base threshold
((1/2−2u)e−1)D. The last has thresholds D/4 and (e−1)D/16.
This uses s=M², T≥s³, M≥1000 and u=1/M, for all positive powers. -/
public theorem count_input : CountInput := by
  intro p s T M _ _ K _ _ u D hD hu hM hs hT c
  let d := T*p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d,hD]
  rw [hDd]
  have hd : s^3 * p^(s-1) ≤ d := Nat.mul_le_mul_right _ hT
  have hp := (Fact.out (p:=p.Prime)).pos
  obtain ⟨R,h⟩ := params hp hM hs hd
  rw [← hu] at h
  have hu0 : 0 < u := by
    rw [hu]
    have hm : 0 < M := by omega
    positivity
  obtain ⟨L,U,B,hcard,hU,hB⟩ := pack hp h
  have htotal : Fintype.card ((i : Fin 3) × B i) < U.card := by
    simpa only [Fintype.card_sigma,Fintype.card_coe] using hcard
  let ℓ : ((i : Fin 3) × B i) → WP (Fin 2) s K →ₗ[K] K := fun ⟨i,q⟩ =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f,hf,hsupp,hkill⟩ := solve htotal ℓ
  refine ⟨f,hf,fun a ha => (hU a (hsupp ha)).1,fun i => ?_⟩
  apply meets (L:=L) hu0 (Nat.cast_nonneg _)
  · exact homog_pull (c i) (fun a ha => (hU a (hsupp ha)).1)
  · exact energy_pull (c i) (fun a ha => (hU a (hsupp ha)).2)
  · exact fun e a hbad => hkill ⟨i,⟨(e,a),(hB i e a).mp hbad⟩⟩

end ABCHeight.Asym
