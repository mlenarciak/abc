import Envelope
import OAI.NumberTheory.ABC.Effective.EffectiveBound
import OAI.NumberTheory.ABC.Effective.PrimitiveRecursion

/-!
Derive OpenAI's original formal specification as a corollary, and give
an exact replacement for its cutoff, list, maximum code and dyadic
approximations. Neither published ABC Main module is used.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real

theorem recover_log : LogRadicalBound := by
  intro η hy hhalf a b c ha hb hab hc h
  let δ := η/(1-η)
  have hy' : 0 < 1-η := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have e : (1-η)*(1+δ) = 1 := by unfold δ; field_simp; ring
  have hj : Adequate δ (oldIndex η) := by
    have := all_indices hd hy hhalf e.ge
    exact (least hd _).mp (by omega)
  rw [same_tower] at h
  have h' := mul_lt_mul_of_pos_left (shifted hd hj ha hb hab hc h) hy'
  rwa [← mul_assoc, e, one_mul] at h'

theorem recover_spec : EffectiveBound :=
  effective_abc_of_log_radical_bound recover_log

theorem exact_value {δ : ℝ} (hd : 0 < δ) {t : RawTriple} :
    globalBest δ t ↔ Admissible t ∧ ratio δ t = optimum δ := by
  constructor
  · intro h
    exact ⟨h.1,(least_multiplier h).unique (isLeast_optimum recover_log hd)⟩
  · rintro ⟨ht,e⟩
    refine ⟨ht, fun u hu => ?_⟩
    rw [e]
    exact ratio_le_optimum_of_admissible recover_log hd hu

theorem all_ties {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {t : RawTriple} :
    t ∈ reducedWinners p q ↔ t ∈ winners p q := by
  rw [reduced_iff hp hq,exact_value (by positivity),mem_winners_global recover_log hp hq]

def smallPower (p q : ℕ) : ℕ × ℕ := powerCode p q ((reducedWinners p q).headD base)

private lemma head_in {α : Type} {L : List α} (d : α) (h : L ≠ []) : L.headD d ∈ L := by
  cases L with
  | nil => contradiction
  | cons a xs => exact List.mem_cons_self

theorem smallPower_exact {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let δ := (p:ℝ)/q
    let v := smallPower p q
    0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
      optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
      ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊ := by
  intro δ v
  let t := (reducedWinners p q).headD base
  have ht := (reduced_iff hp hq).mp (head_in base (reduced_nonempty hp hq))
  have hv : 0 < v.2 := pow_pos (support_pos t) _
  have e : optimum δ ^ q = (v.1:ℝ) / v.2 := by
    rw [← ((exact_value (by positivity : 0 < δ)).mp ht).2]
    exact pow_ratio _ hq _
  refine ⟨hv,e,?_,dyadic_eq hq v hv (optimum_pos _).le e⟩
  rw [← e, Real.pow_rpow_inv_natCast (optimum_pos _).le hq.ne']

theorem identical_codes {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hdiv : ¬q ∣ p) :
    smallPower p q = maximumPower p q := by
  let t := (reducedWinners p q).headD base
  let u := (winners p q).headD (1,1,2)
  have ht : globalBest ((p:ℝ)/q) t :=
    (reduced_iff hp hq).mp (head_in base (reduced_nonempty hp hq))
  have hu : globalBest ((p:ℝ)/q) u :=
    (reduced_iff hp hq).mp ((all_ties hp hq).mpr (head_in _ (winners_ne_nil hp hq)))
  have h := same_record hq hdiv ht hu
  exact congrArg (fun x : ℕ × ℕ => (x.2^q,x.1^(p+q))) h

#print axioms recover_log
#print axioms recover_spec
#print axioms smallPower_exact
#print axioms all_ties
#print axioms identical_codes

end ABCHeight.Direct
