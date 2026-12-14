import WittStretchAxis

/-! # The multiplied leading coefficient as a binomial -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {N i h : ℕ} {d : Exp}

def stretchFace (p N i : ℕ) [Fact p.Prime] [CharP k p]
    (d : Exp) (P : MP k) (z : k) : Polynomial k :=
  ∑ e ∈ P.support with Index p i e = Index p i d,
    C (P.coeff e) * ∏ j ∈ e.support, (stretchPoly p N z).coeff j ^ e j

lemma stretchFace_eval (P : MP k) (r z : k) :
    (stretchFace p N i d P z).eval r =
      MvPolynomial.eval (stretchValue p N z r * multiplier (stretchAuxAt p N r)).coeff
        (initial p (Index p i d) i P) := by
  simp only [stretchFace,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,stretchPoly_eval,
    initial,selectTerms,map_sum,MvPolynomial.eval_monomial,Finsupp.prod]

lemma Leading.stretch_top (hl : Leading p N I f i d) (hN : stretchSize k p h N)
    (hfit : ∀ e ∈ (f i).support, Fits h e) (z : k) :
    TopAt (stretchFace p N i d (f i) z) (p^2 * tailWt N d)
      ((f i).coeff d * (z^p+1)^(tailWt p d)) := by
  let s := (f i).support.filter fun e => Index p i e = Index p i d
  let A (e : Exp) := C ((f i).coeff e) *
    ∏ j ∈ e.support, (stretchPoly p N z).coeff j ^ e j
  have ht (e : Exp) (he : e ∈ s) :
      TopAt (A e) (p^2 * tailWt N e) ((f i).coeff e * (z^p+1)^(tailWt p e)) := by
    rw [← arcPower_sum,← stretchLead_prod]
    exact TopAt.monomial _ _ (fun j hj => stretchPoly_top hN z
      (hfit e (mem_filter.mp he).1 j hj))
  have hD (e : Exp) (he : e ∈ s) : p^2 * tailWt N e ≤ p^2 * tailWt N d := by
    obtain ⟨he,hI⟩ := mem_filter.mp he
    exact Nat.mul_le_mul_left _ (((hl.2 i e ⟨hl.1.1,he⟩).2 hI).1)
  have hd : d ∈ s := mem_filter.mpr ⟨hl.1.2,rfl⟩
  change TopAt (∑ e ∈ s, A e) _ _
  refine ⟨natDegree_sum_le_of_forall_le s _ (fun e he =>
    (ht e he).1.trans (hD e he)),?_⟩
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem d hd]
  · exact (ht d hd).2
  intro e he hne
  apply coeff_eq_zero_of_natDegree_lt
  refine (ht e he).1.trans_lt (lt_of_le_of_ne (hD e he) ?_)
  intro ht'
  have hu : e ∈ s.filter fun u => p^2 * tailWt N u = p^2 * tailWt N d :=
    mem_filter.mpr ⟨he,ht'⟩
  rw [show (s.filter fun u => p^2 * tailWt N u = p^2 * tailWt N d) = _ from
    hl.tail_single,mem_singleton] at hu
  exact hne hu

end ABCHeight.WittArc
