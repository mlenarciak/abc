import ABCHeight.Descent.Geometric
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Monomial support of geometric probes

The probe is linear in the ordinary variables and defined over the
constant ring of the distinguished polynomial variable. Every surviving
bidegree comes from the same bidegree of the input polynomial.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {K L σ τ : Type*} [CommRing K] [Field L] [Fintype τ]

lemma homogeneous_moment (w : σ → ℕ) (f : K →+* L) (u : τ → L)
    {A : MP σ (Polynomial K)} {q : ℕ} (h : A.IsHomogeneous q) :
    (momentMap w f u A).IsHomogeneous q := by
  rw [momentMap,coe_eval₂Hom,← one_mul q]
  refine h.eval₂ _ _ (fun r => isHomogeneous_C _ _) ?_
  intro i
  apply IsHomogeneous.sum
  intro j _
  rw [mul_comm]
  exact isHomogeneous_C_mul_X _ _

lemma moment_monomial (w : σ → ℕ) (f : K →+* L) (u : τ → L)
    (d : σ →₀ ℕ) (a : Polynomial K) :
    ∃ B : MP τ L, momentMap w f u (monomial d a) =
      C (a.map f) * MvPolynomial.map Polynomial.C B := by
  refine ⟨d.prod (fun i n => (∑ j, X j * C (u j ^ w i))^n),?_⟩
  rw [momentMap,eval₂Hom_monomial,map_finsuppProd]
  simp

lemma moment_origin (w : σ → ℕ) (f : K →+* L) (u : τ → L)
    (P : MP σ (Polynomial K)) {e : τ →₀ ℕ} {n : ℕ}
    (h : ((momentMap w f u P).coeff e).coeff n ≠ 0) :
    ∃ d ∈ P.support, d.degree = e.degree ∧ (P.coeff d).coeff n ≠ 0 := by
  rw [P.as_sum,map_sum,coeff_sum,Polynomial.finsetSum_coeff] at h
  obtain ⟨d,hd,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨d,hd,?_,?_⟩
  · have hm := homogeneous_moment w f u (isHomogeneous_monomial (P.coeff d) (d:=d) rfl)
    by_contra he
    rw [hm.coeff_eq_zero (Ne.symm he),Polynomial.coeff_zero] at hn
    contradiction
  obtain ⟨B,hB⟩ := moment_monomial w f u d (P.coeff d)
  intro hz
  rw [hB,coeff_C_mul,coeff_map,Polynomial.coeff_mul_C,Polynomial.coeff_map,hz,
      map_zero,zero_mul] at hn
  contradiction

lemma moment_survivor (w : σ → ℕ) (f : K →+* L) (u : τ → L)
    (P : MP σ (Polynomial K)) {q : ℕ}
    (h : momentMap w f u (homogeneousComponent q P) ≠ 0) :
    ∃ e ∈ (momentMap w f u P).support, e.degree = q := by
  obtain ⟨e,he⟩ := exists_coeff_ne_zero h
  have hm := homogeneous_moment w f u (homogeneousComponent_isHomogeneous q P)
  have heq : e.degree = q := by
    by_contra hh
    exact he (hm.coeff_eq_zero hh)
  refine ⟨e,mem_support_iff.mpr ?_,heq⟩
  let T := P - homogeneousComponent q P
  have ht : (momentMap w f u T).coeff e = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    by_contra hn
    obtain ⟨d,_,hd,hd'⟩ := moment_origin w f u T hn
    rw [heq] at hd
    apply hd'
    simp [T,coeff_homogeneousComponent,hd]
  rw [show P = T + homogeneousComponent q P from (sub_add_cancel _ _).symm,map_add]
  simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ht,zero_add] using he

variable [IsDomain K]

theorem geometric_survivor (w : σ → ℕ) (hw : Function.Injective w)
    {P : MP σ (Polynomial K)} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    ∃ (m : ℕ) (u : Fin m → Auxiliary σ K), (∀ j, u j ≠ 0) ∧
      ∃ e ∈ (momentMap w (liftCoeff.comp C) u P).support, e.degree = d.degree := by
  have hn : homogeneousComponent d.degree P ≠ 0 := by
    rw [← support_nonempty,support_homogeneousComponent]
    exact ⟨d,Finset.mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨m,u,hu,he⟩ := moment_nonzero w hw hn
  exact ⟨m,u,hu,moment_survivor w _ u P he⟩

end ABCHeight.Descent.Tangent
