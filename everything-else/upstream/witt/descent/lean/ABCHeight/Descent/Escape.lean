import ABCHeight.Descent.Fixed
import ABCHeight.Descent.Moment

/-!
# Sharp generic degree consequence of tangent invariance

On each ordinary homogeneous slice, a common order m at zero costs m,
and independence in the two tangent directions costs an additional
twice the ordinary degree. No assumption on characteristic is required.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

universe u v

variable {K : Type u} {L : Type (max u v)} {σ : Type v} {τ : Type} [CommRing K] [Field L] [Fintype τ]

lemma fixed_divisor {w : σ → ℕ} {P : MP σ K[X]} (h : FixedAt w X P)
    (f : K →+* L) (u : τ → L) (e : τ →₀ ℕ) :
    (∏ j, (C (u j) - X)^(2 * e j)) ∣ (momentMap w f u P).coeff e := by
  let g : K[X] →+* MP τ L[X] := MvPolynomial.C.comp (mapRingHom f)
  have he : (momentMap w f u P).coeff e =
      (MvPolynomial.eval₂Hom g (fun i =>
        ∑ j, MvPolynomial.X j * MvPolynomial.C ((C (u j)) ^ w i)) P).coeff e := by
    simp only [momentMap,map_pow,g]
  rw [he]
  refine transverse w (fun x => MvPolynomial.eval₂Hom g x P) X (fun j => C (u j)) e ?_ ?_
  · intro a b x
    have hh := h g a b x
    rw [show g X = MvPolynomial.C X by simp [g]] at hh
    exact hh
  intro φ hc x
  rw [carry_plain,show φ.comp g = g from (RingHom.comp_assoc _ _ _).symm.trans (by rw [hc])]

lemma two_costs {F : Type*} [Field F] {A B : F[X]} {m : ℕ} (hn : A ≠ 0) (h0 : X^m ∣ A)
    (hB : eval 0 B ≠ 0) (hb : B ∣ A) :
    m + B.natDegree ≤ A.natDegree := by
  obtain ⟨Q,rfl⟩ := hb
  have hh : m ≤ rootMultiplicity 0 (B*Q) := by
    rw [le_rootMultiplicity_iff hn,map_zero,sub_zero]
    exact h0
  rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero (show ¬B.IsRoot 0 from hB),zero_add] at hh
  obtain ⟨hb0,hq⟩ := mul_ne_zero_iff.mp hn
  have hg := natDegree_le_of_dvd ((le_rootMultiplicity_iff hq).mp hh) hq
  rw [map_zero,sub_zero,natDegree_X_pow] at hg
  rw [natDegree_mul hb0 hq,add_comm]
  exact Nat.add_le_add_left hg _

lemma tangent_cost {w : σ → ℕ} {P : MP σ K[X]} (h : FixedAt w X P)
    (f : K →+* L) {u : τ → L} (hu : ∀ j, u j ≠ 0) {e : τ →₀ ℕ}
    (he : e ∈ (momentMap w f u P).support) {m : ℕ}
    (hm : ∀ d ∈ P.support, d.degree = e.degree → X^m ∣ P.coeff d) :
    m + 2 * e.degree ≤ ((momentMap w f u P).coeff e).natDegree := by
  let A := (momentMap w f u P).coeff e
  have hn : A ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hz : X^m ∣ A := by
    rw [X_pow_dvd_iff]
    intro n hnm
    by_contra ht
    obtain ⟨d,hd,hq,hc⟩ := moment_origin w f u P ht
    exact hc (X_pow_dvd_iff.mp (hm d hd hq) n hnm)
  have hb : ∀ j, eval 0 ((C (u j)-X)^(2*e j)) ≠ 0 := by
    intro j
    rw [eval_pow,eval_sub,eval_C,eval_X,sub_zero]
    exact pow_ne_zero _ (hu j)
  have hv : eval 0 (∏ j, (C (u j)-X)^(2*e j)) ≠ 0 := by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  have ht := two_costs hn hz hv (fixed_divisor h f u e)
  rw [natDegree_prod _ _ (fun j _ h0 => hb j (by rw [h0,eval_zero]))] at ht
  have hc : ∀ j, (C (u j)-X).natDegree = 1 := by
    intro j
    rw [← natDegree_neg, neg_sub,natDegree_X_sub_C]
  simpa only [natDegree_pow,hc,mul_one,Finsupp.degree_eq_sum,Finset.mul_sum] using ht

variable [IsDomain K]

/-- Every occupied ordinary degree has a coefficient reaching the
tangent lower bound in the distinguished variable. -/
theorem escape {w : σ → ℕ} (hw : Function.Injective w)
    {P : MP σ K[X]} (h : FixedAt w X P) {d : σ →₀ ℕ} (hd : d ∈ P.support)
    {m : ℕ} (hm : ∀ j ∈ P.support, j.degree = d.degree → X^m ∣ P.coeff j) :
    ∃ j ∈ P.support, j.degree = d.degree ∧ m + 2*d.degree ≤ (P.coeff j).natDegree := by
  obtain ⟨s,u,hu,e,he,hq⟩ := geometric_survivor w hw hd
  let f := (liftCoeff (σ:=σ) (K:=K)).comp MvPolynomial.C
  have ht := tangent_cost h f hu he (m:=m) (fun j hj hq' => hm j hj (hq'.trans hq))
  have hl := leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
  rw [← coeff_natDegree] at hl
  obtain ⟨j,hj,hje,hc⟩ := moment_origin w f u P hl
  rw [hq] at ht
  exact ⟨j,hj,hje.trans hq,ht.trans (le_natDegree_of_ne_zero hc)⟩

end ABCHeight.Descent.Tangent
