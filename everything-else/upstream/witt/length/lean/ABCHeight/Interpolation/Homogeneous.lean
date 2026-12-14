import ABCHeight.Interpolation.SeveralShifts
import Mathlib.Data.Finsupp.Option
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The independent homogenizing variable

The coordinate none represents B with weight one. Homogeneous
polynomials remain nonzero on specializing B to one, over any ring.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

abbrev BPoly (K : Type*) [CommRing K] := MvPolynomial (Option ℕ) K
abbrev BExp := Option ℕ →₀ ℕ
def bWeights (w : ℕ → ℕ) : Option ℕ → ℕ := fun i => i.elim 1 w
def bUses (r : ℕ) (P : BPoly K) : Prop :=
  ∀ d ∈ P.support, d.some.support ⊆ range r

lemma bWeights_apply (w : ℕ → ℕ) (d : BExp) :
    Finsupp.weight (bWeights w) d = d none + Finsupp.weight w d.some := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_option_index _ _ (by simp) (by simp [add_mul])]
  simp [bWeights]

def atOne : BPoly K →ₐ[K] MP K := aeval fun i => i.elim 1 X

lemma atOne_monomial (d : BExp) (a : K) :
    atOne (monomial d a) = monomial d.some a := by
  unfold atOne
  rw [aeval_monomial, Finsupp.prod_option_index _ _ (by simp) (by simp [pow_add])]
  conv_rhs => rw [monomial_eq]
  change C a * ((1 : MP K) ^ d none * _) = _
  simp only [one_pow, one_mul, Option.elim_some]

lemma atOne_support {P : BPoly K} {e : Exp} (he : e ∈ (atOne P).support) :
    ∃ d ∈ P.support, d.some = e := by
  conv at he => pattern P; rw [P.as_sum]
  rw [map_sum] at he
  obtain ⟨d,hd,h⟩ := mem_biUnion.mp (support_sum he)
  refine ⟨d,hd,?_⟩
  rw [atOne_monomial, mem_support_iff, coeff_monomial] at h
  by_contra h'
  simp [h'] at h

lemma atOne_uses {P : BPoly K} {r : ℕ} (h : bUses r P) : Uses r (atOne P) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := atOne_support he
  exact h d hd

lemma atOne_ne {P : BPoly K} {w : ℕ → ℕ} {L : ℕ} (hn : P ≠ 0)
    (hh : IsWeightedHomogeneous (bWeights w) P L) : atOne P ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  have hc : (atOne P).coeff d.some = P.coeff d := by
    conv_lhs => pattern P; rw [P.as_sum]
    rw [map_sum, coeff_sum, sum_eq_single_of_mem d hd]
    · rw [atOne_monomial, coeff_monomial, ite_eq_left rfl]
    intro e he hne
    rw [atOne_monomial, coeff_monomial]
    refine ite_eq_right fun heq => hne ?_
    have h := (hh (mem_support_iff.mp he)).trans (hh (mem_support_iff.mp hd)).symm
    rw [bWeights_apply, bWeights_apply, heq] at h
    exact (Finsupp.optionElim_some e).symm.trans (by
      rw [Nat.add_right_cancel h, heq, Finsupp.optionElim_some])
  intro h
  exact mem_support_iff.mp hd (by simp [← hc, h])

lemma atOne_band {P : BPoly K} {w : ℕ → ℕ} {L D : ℕ}
    (hh : IsWeightedHomogeneous (bWeights w) P L) (hb : degreeOf none P ≤ D)
    {e : Exp} (he : e ∈ (atOne P).support) :
    Finsupp.weight w e ≤ L ∧ L ≤ Finsupp.weight w e + D := by
  obtain ⟨d,hd,rfl⟩ := atOne_support he
  have h := hh (mem_support_iff.mp hd)
  rw [bWeights_apply] at h
  have ht := (monomial_le_degreeOf none hd).trans hb
  omega

lemma homogeneous_eval {P : BPoly K} {W : Option ℕ → ℕ} {L : ℕ}
    (hh : IsWeightedHomogeneous W P L) (F : Option ℕ → BPoly K)
    (hF : ∀ i, IsWeightedHomogeneous W (F i) (W i)) :
    IsWeightedHomogeneous W (aeval F P) L := by
  conv => pattern P; rw [P.as_sum]
  rw [map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, ← hh (mem_support_iff.mp hd), Finsupp.weight_apply]
  exact (IsWeightedHomogeneous.prod d.support (fun i => (F i) ^ d i)
    (fun i => d i • W i) (fun i _ => (hF i).pow (d i))).C_mul _

lemma atOne_eval (P : BPoly K) (F : Option ℕ → BPoly K) (f : ℕ → MP K)
    (hB : atOne (F none) = 1) (hF : ∀ i, atOne (F (some i)) = f i) :
    atOne (aeval F P) = aeval f (atOne P) := by
  have h : (atOne (K:=K)).comp (aeval F) = (aeval f).comp atOne := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    unfold atOne
    rw [aeval_X]
    cases i with
    | none => simpa only [atOne, Option.elim_none, map_one] using hB
    | some i => simpa only [atOne, Option.elim_some, aeval_X] using hF i
  exact DFunLike.congr_fun h P

end ABCHeight.Interpolation
