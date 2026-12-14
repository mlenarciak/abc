import WittFourInverse

/-! # The restriction to the highest coordinate -/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

private lemma silent_mul {A : Type*} [CommRing A] [CharP A p]
    (j : ℕ) (Z T : WittVector p A) (hz : ∀ i < j, Z.coeff i = 0)
    (ht : T.coeff 0 = 0) : (Z*T).coeff j = 0 := by
  induction j generalizing Z T with
  | zero => rw [mul_coeff_zero,ht,mul_zero]
  | succ j ih =>
    rw [← V_drop Z (hz 0 (Nat.succ_pos _)),← verschiebung_mul_frobenius,
      verschiebung_coeff_succ]
    exact ih _ _ (fun i hi => hz _ (Nat.succ_lt_succ hi))
      (by rw [coeff_frobenius_charP,ht,zero_pow (Fact.out : p.Prime).pos.ne'])

private lemma silent_inverse {A : Type*} [CommRing A] [CharP A p]
    (j : ℕ) (Z : WittVector p A) (hz : ∀ i < j, Z.coeff i = 0)
    (hz0 : Z.coeff 0 = 0) : (inverseSum j Z).coeff j = -Z.coeff j := by
  have hn : ∀ i < j, (-Z).coeff i = 0 := by
    simpa only [zero_sub] using sub_low_zero (0:WittVector p A) Z j
      (fun i hi => by rw [WittVector.zero_coeff,hz i hi])
  have he : (-Z).coeff j = -Z.coeff j := by
    simpa only [zero_sub,WittVector.zero_coeff] using sub_coeff_eq (0:WittVector p A) Z j
      (fun i hi => by rw [WittVector.zero_coeff,hz i hi])
  have hn0 : (-Z).coeff 0 = 0 := by
    have hu := map_neg (WittVector.constantCoeff : WittVector p A →+* A) Z
    change (-Z).coeff 0 = -Z.coeff 0 at hu
    rw [hu,hz0,neg_zero]
  have hi : truncate (j+1) (inverseSum j Z) = truncate (j+1) (-Z) := by
    rw [inverseSum,map_sum,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · rw [pow_zero,zero_add,pow_one,one_mul]
    intro t _ ht
    apply (mem_ker_truncate _ _).mpr
    intro i hi
    rw [pow_succ,mul_comm _ (-Z),← mul_assoc,mul_comm _ (-Z),mul_assoc]
    apply silent_mul _ _ _ (fun a ha => hn a (by omega))
    rw [mul_coeff_zero]
    have hx : ((-Z)^t).coeff 0 = 0 := by
      change WittVector.constantCoeff ((-Z)^t) = (0:A)
      rw [map_pow,show WittVector.constantCoeff (-Z) = 0 from hn0,zero_pow ht]
    rw [hx,mul_zero]
  refine Eq.trans ?_ he
  exact congrArg (fun U : TruncatedWittVector p (j+1) A =>
    U.coeff ⟨j,Nat.lt_succ_self j⟩) hi

def highAxis (k : Type*) [Field k] : MP k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun t => if t=2 then Polynomial.X else 0)

lemma highAxis_var (j : ℕ) :
    highAxis k (MvPolynomial.X j) = if j=2 then Polynomial.X else 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma highAxis_opp {j : ℕ} (hj : j ≤ 2) :
    highAxis k (oppCoord p j) = -(if j=2 then Polynomial.X else 0) := by
  let Z := WittVector.mk p (fun t => if t=2 then (Polynomial.X : Polynomial k) else 0)
  have he : WittVector.map (highAxis k) (WittVector.mk p MvPolynomial.X) = Z := by
    ext1 t
    exact highAxis_var t
  rw [oppCoord,inverseTerm,pow_one,← WittVector.map_coeff,inverseSum_map,he]
  refine silent_inverse j Z ?_ ?_
  · intro i hi
    exact ite_eq_right (by omega : i ≠ 2)
  · rfl

lemma highAxis_detects {Q : MP k} {b : ℕ} (h : (highAxis k Q).coeff b ≠ 0) :
    Finsupp.single 2 b ∈ Q.support := by
  by_contra ht
  apply h
  rw [MvPolynomial.as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun e he => ?_
  rw [highAxis,MvPolynomial.eval₂Hom_monomial]
  by_cases hu : ∃ t ∈ e.support, t ≠ 2
  · obtain ⟨t,ht',hneq⟩ := hu
    rw [Finsupp.prod,Finset.prod_eq_zero ht',mul_zero,Polynomial.coeff_zero]
    rw [ite_eq_right hneq,zero_pow (Finsupp.mem_support_iff.mp ht')]
  push Not at hu
  have he' : e = Finsupp.single 2 (e 2) := by
    ext1 t
    by_cases h2 : t=2
    · rw [h2,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h2,Finsupp.notMem_support_iff.mp (fun hh => h2 (hu _ hh))]
  have hh : b ≠ e 2 := by
    intro hb
    exact ht (hb.symm ▸ (he' ▸ he : Finsupp.single 2 (e 2) ∈ Q.support))
  rw [he']
  rw [Finsupp.prod_single_index (by simp),ite_eq_left rfl,
    Polynomial.coeff_C_mul_X_pow,ite_eq_right hh]

end ABCHeight.WittArc
