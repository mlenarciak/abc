import WittEndProduct
import WittArc

/-!
# First coefficient extraction by Teichmüller scaling
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial WittVector

abbrev EndTerm := (_ : ℕ) × Exp

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {m N i : ℕ} {d : Exp}

def endTerms (I : Finset ℕ) (f : ℕ → MP k) : Finset EndTerm :=
  I.sigma fun i => (f i).support

@[simp] theorem mem_endTerms {u : EndTerm} : u ∈ endTerms I f ↔ Active I f u.1 u.2 :=
  Finset.mem_sigma

def endValue (p : ℕ) [Fact p.Prime] (f : ℕ → MP k) (W : WittVector p k)
    (u : EndTerm) (x : k) : k :=
  x^u.1 * (f u.1).coeff u.2 *
    ∏ j ∈ u.2.support, (W + teichmuller p (x^p)).coeff j ^ u.2 j

theorem end_scale_product (s : k) (V : WittVector p k) (d : Exp) :
    (∏ j ∈ d.support, (teichmuller p s * V).coeff j ^ d j) =
      s^(wt p d) * ∏ j ∈ d.support, V.coeff j ^ d j := by
  simp only [scale_coeff, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp_rw [← pow_mul]
  exact Finset.prod_pow_eq_pow_sum d.support _ _

theorem end_scaled (W : WittVector p k) (f : ℕ → MP k) (I : Finset ℕ) (s x : k) :
    (∑ r ∈ I, (s*x)^r * MvPolynomial.eval
      (teichmuller p (s^p) * W + teichmuller p ((s*x)^p)).coeff (f r)) =
      ∑ u ∈ endTerms I f, s^(Index p u.1 u.2) * endValue p f W u x := by
  have hw : teichmuller p (s^p) * W + teichmuller p ((s*x)^p) =
      teichmuller p (s^p) * (W + teichmuller p (x^p)) := by
    rw [mul_pow,map_mul,mul_add]
  rw [endTerms,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [hw, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [end_scale_product]
  simp only [endValue, Index, pow_add, pow_mul, mul_pow]
  ring

theorem Opposite.scaled (hm : Opposite p I f m) (W : WittVector p k) (s : k) :
    Small m (fun x => ∑ u ∈ endTerms I f,
      s^(Index p u.1 u.2) * endValue p f W u x) := by
  obtain ⟨P,hP,hval⟩ := hm (teichmuller p (s^p) * W)
  refine ⟨P.comp (C s * X),?_,fun x => ?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul_right _ hP).trans
      ((Nat.mul_le_mul_left m ((natDegree_C_mul_le s X).trans natDegree_X_le)).trans
        (by simp))
  rw [eval_comp,eval_mul,eval_C,eval_X,hval,end_scaled]

def endMax (p : ℕ) (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) :=
  (endTerms I f).filter fun u => Index p u.1 u.2 = Index p i d

theorem Leading.max_value [Infinite k] (hl : Leading p N I f i d) (hm : Opposite p I f m)
    (W : WittVector p k) : Small m (fun x => ∑ u ∈ endMax p I f i d, endValue p f W u x) := by
  let L (u : EndTerm) := Index p u.1 u.2
  let P (u : EndTerm) (x : k) := monomial (L u) (endValue p f W u x)
  have hD (u : EndTerm) (hu : u ∈ endTerms I f) : L u ≤ Index p i d :=
    (hl.2 _ _ (mem_endTerms.mp hu)).1
  have hdeg (u : EndTerm) (_ : u ∈ endTerms I f) (x : k) : (P u x).natDegree ≤ L u :=
    natDegree_monomial_le _
  have heval (s : k) : Small m (fun x => ∑ u ∈ endTerms I f, (P u x).eval s) := by
    simpa only [P,L,eval_monomial,mul_comm] using hm.scaled W s
  simpa only [P,L,coeff_monomial,ite_true,endMax] using
    small_top_sum _ _ _ hD hdeg heval

end ABCHeight.WittArc
