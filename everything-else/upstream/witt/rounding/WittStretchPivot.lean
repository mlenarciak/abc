import WittStretchExtract

/-! # A shifted boundary plane at each admissible binomial coefficient -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {N a b h : ℕ} {d : Exp} {Q : MP k}

lemma Leading.stretch_pivot (hl : Leading p N I (chart p h Q) a d)
    (hN : stretchSize k p h N) (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hb : ¬ p ∣ (tailWt p d).choose b) :
    let B := p*(tailWt p d-b)
    let D := Index p a d
    D + (h+1)*B ≤ (h+1)*a ∧
    ∃ (P : MP k) (R : WittVector p k), ((plane h (layer p P a) R).coeff B).coeff
      ((h+1)*a-D-(h+1)*B) ≠ 0 := by
  let D := Index p a d
  let B := p*(tailWt p d-b)
  let f := chart p h Q a
  let P (r : k) := stretch h Q (stretchAuxAt p N r)
  let M (r : k) := plane h (layer p (P r) a) (flagAxis p N r)
  let F (r : k) :=
    if D ≤ (h+1)*a then rowPoly (M r) (h+1) ((h+1)*a-D) else 0
  let J (z : k) := stretchFace p N a d f z
  have hc : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hl.1.2
  have hb' : ((tailWt p d).choose b : k) ≠ 0 := by
    rwa [Ne,CharP.cast_eq_zero_iff k p]
  have hd : ∀ e ∈ f.support, Index p a e ≤ D :=
    fun e he => (hl.2 a e ⟨hl.1.1,he⟩).1
  have hF (r z : k) : (F r).eval z = (J z).eval r := by
    have hfit : ∀ e ∈ (P r).support, Fits (h+1) e := fun _ he => mem_trim (h+1) _ he
    have ht := stretch_initial hQ hd (stretchAuxAt p N r)
    have hv := (curve_order hfit ht.1 (flagAxis p N r) z).2
    refine Eq.trans ?_ (hv.trans ((ht.2 (stretchValue p N z r)).trans
      (stretchFace_eval f r z).symm))
    unfold F
    split
    · exact row_eval _ _ _ _
    · exact eval_zero
  have htop := hl.stretch_top hN (chart_fits h Q a)
  obtain ⟨r,hr⟩ := TopAt.stretch_extract hc hb' J F htop hF
  unfold F at hr
  split at hr
  next hleD =>
    rw [row_coeff] at hr
    split at hr
    · next hrow => exact ⟨by dsimp only [D,B] at *; omega,P r,flagAxis p N r,hr⟩
    · exact (hr rfl).elim
  next => exact (hr (coeff_zero _)).elim

end ABCHeight.WittArc
