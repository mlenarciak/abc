import WittSharp

/-!
# The boundary plane has a prescribed nonzero coefficient

The leading coefficient in the auxiliary specialization is a single
monomial in the profile parameter. Univariate interpolation now shows
that one of the boundary planes contains this monomial on the corresponding
row. The result records both plane exponents, refining the degree bound.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {N i : ℕ} {d : Exp}

theorem TopAt.interpolate [Infinite k] {D b : ℕ} {c : k} (hc : c ≠ 0)
    (A F : k → Polynomial k) (hA : ∀ z, TopAt (A z) D (c*z^b))
    (hF : ∀ r z, (F r).eval z = (A z).eval r) :
    ∃ r, (F r).coeff b ≠ 0 := by
  classical
  obtain ⟨s,_,hs⟩ :=
    (Set.infinite_univ : (Set.univ : Set k).Infinite).exists_subset_card_eq (D+1)
  let w (t : k) := (∏ u ∈ s.erase t, (t-u))⁻¹
  have he : C c * X^b = ∑ t ∈ s, C (w t) * F t := by
    apply Polynomial.funext
    intro z
    have hd : (A z).degree < (s.card : WithBot ℕ) := by
      refine degree_le_natDegree.trans_lt ?_
      rw [hs]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hA z).1)
    have hi : Set.InjOn (fun t : k => t) s := Set.injOn_id _
    have H := Lagrange.coeff_eq_sum hi hd
    rw [hs,Nat.add_sub_cancel] at H
    rw [eval_mul,eval_C,eval_pow,eval_X,← (hA z).2,H,eval_finsetSum]
    apply Finset.sum_congr rfl
    intro t _
    rw [eval_mul,eval_C,hF,div_eq_mul_inv,mul_comm]
  by_contra! h
  apply hc
  have hh := congrArg (fun P => (P : Polynomial k).coeff b) he
  simpa only [coeff_C_mul,coeff_X_pow_self,mul_one,finsetSum_coeff,h,mul_zero,
    Finset.sum_const_zero] using hh

def flagAxis (p N : ℕ) [Fact p.Prime] (r : k) : WittVector p k :=
  WittVector.map (evalRingHom r) (drop (endAxis p N k))

def flagPoly (p N i : ℕ) [Fact p.Prime] [CharP k p]
    (d : Exp) (P : MP k) (z : k) : Polynomial k :=
  ∑ e ∈ P.support with Index p i e = Index p i d,
    C (P.coeff e) * ∏ j ∈ e.support, arcPoly p N z j ^ e j

theorem flagPoly_eval (P : MP k) (r z : k) :
    (flagPoly p N i d P z).eval r =
      profileFun p (initial p (Index p i d) i P) (flagAxis p N r) z := by
  simp only [flagPoly,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,arcPoly_eval,
    flagAxis,profileFun,initial,selectTerms,map_sum,MvPolynomial.eval_monomial,Finsupp.prod]

theorem Leading.flag_top (hl : Leading p N I f i d) (hN : tailSize p I f N) (z : k) :
    TopAt (flagPoly p N i d (f i) z) (p^2 * tailWt N d)
      ((f i).coeff d * z^(p * tailWt p d)) := by
  let s := (f i).support.filter fun e => Index p i e = Index p i d
  let A (e : Exp) := C ((f i).coeff e) * ∏ j ∈ e.support, arcPoly p N z j ^ e j
  have ht (e : Exp) (he : e ∈ s) :
      TopAt (A e) (p^2 * tailWt N e) ((f i).coeff e * z^(p * tailWt p e)) := by
    rw [← arcPower_sum,← arcLead_prod]
    exact TopAt.monomial _ _ (fun j hj => arcPoly_top (hN i hl.1.1 e
      (mem_filter.mp he).1 j hj) z)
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

variable [Infinite k] {h : ℕ} {Q : MP k}

/-- The degree comparison and the actual nonzero plane coefficient
behind it, at any selected layer. -/
theorem Leading.pivot (hl : Leading p N I (chart p h Q) i d)
    (hN : tailSize p I (chart p h Q) N)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e) :
    Index p i d + (h+1)*(p*tailWt p d) ≤ (h+1)*i ∧
    ∃ R : WittVector p k, ((plane h (layer p Q i) R).coeff (p*tailWt p d)).coeff
      ((h+1)*i - Index p i d - (h+1)*(p*tailWt p d)) ≠ 0 := by
  let D := Index p i d
  let F (r : k) := if D ≤ (h+1)*i then
    rowPoly (plane h (layer p Q i) (flagAxis p N r)) (h+1) ((h+1)*i-D) else 0
  have hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ D :=
    fun e he => (hl.2 i e ⟨hl.1.1,he⟩).1
  have he (r z : k) : (F r).eval z = (flagPoly p N i d (chart p h Q i) z).eval r := by
    rw [flagPoly_eval,← (curve_order hQ hd (flagAxis p N r) z).2]
    unfold F
    split
    · exact row_eval _ _ _ _
    · exact eval_zero
  have hc := MvPolynomial.mem_support_iff.mp hl.1.2
  obtain ⟨r,hr⟩ := TopAt.interpolate hc _ F (hl.flag_top hN) he
  unfold F at hr
  split at hr
  next hle =>
    rw [row_coeff] at hr
    split at hr
    · next hrow => exact ⟨by unfold D at *; omega,flagAxis p N r,hr⟩
    · exact (hr rfl).elim
  next => exact (hr (coeff_zero _)).elim

end ABCHeight.WittArc
