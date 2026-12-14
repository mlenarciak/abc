import ABCHeight.Interpolation.Existence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Simultaneous additive shifts over any field of positive characteristic

For a nonzero polynomial homogeneous of weight L in B,Y₁,…,Yᵣ,
compare its degree in B before and after each of d independent
translations Yᵢ ↦ Yᵢ+c Bⁱ. The exact general bound includes the
spread of ordinary degrees in Y. When r < p^d this term disappears.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K E : Type*} [Field K] [Field E] {p d : ℕ}

lemma independentMarks_iff [Fact p.Prime] [Module (ZMod p) K] (v : Fin d → K) :
    IndependentMarks p v ↔ LinearIndependent (ZMod p) v := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hv g hg i
    let a (j : Fin d) : Fin p := ⟨(g j).val,(g j).val_lt⟩
    have he : labels p v a = labels p v (fun _ => ⟨0,(Fact.out : p.Prime).pos⟩) := by
      unfold labels
      simp only [Nat.cast_zero, zero_mul, sum_const_zero]
      refine Eq.trans (sum_congr rfl fun j _ => ?_) hg
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (R:=ZMod p)]
      simp [a]
    have hi := congrArg Fin.val (congrFun (hv he) i)
    exact ZMod.val_injective p (by simpa [a] using hi)
  · intro hv a b hab
    let A (t : Fin d → Fin p) (j : Fin d) : ZMod p := ((t j).val : ZMod p)
    have h : ∑ i, (A a i - A b i) • v i = 0 := by
      simp only [A, sub_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr hab
    funext i
    have he := sub_eq_zero.mp (hv _ h i)
    apply Fin.ext
    have ht := congrArg ZMod.val he
    simpa only [A, ZMod.val_natCast_of_lt (a i).isLt, ZMod.val_natCast_of_lt (b i).isLt] using ht

lemma IndependentMarks.map {v : Fin d → K} (hv : IndependentMarks p v)
    (f : K →+* E) : IndependentMarks p (fun i => f (v i)) := by
  intro a b h
  apply hv
  apply f.injective
  simpa only [labels, map_sum, map_mul, map_natCast] using h

lemma bMark_map (f : K →+* E) (P : BPoly K) (c : K) :
    aeval (bMark (f c)) (MvPolynomial.map f P) =
      MvPolynomial.map f (aeval (bMark c) P) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  have he : (fun i => MvPolynomial.map f (bMark c i)) = bMark (f c) := by
    funext i
    cases i <;> simp [bMark]
  rw [he]

variable [Fact p.Prime] [CharP K p]

theorem simultaneous_degree (v : Fin d → K) (hv : IndependentMarks p v) (hd : 1 ≤ d)
    (P : BPoly K) {r t L D₀ D₁ m w : ℕ}
    (hr : 1 ≤ r) (ht : r < (p^d)^t) (hn : P ≠ 0) (hs : bUses r P)
    (hh : IsWeightedHomogeneous bWeight P L) (hb : degreeOf none P ≤ D₀)
    (h₁ : ∀ i, degreeOf none (aeval (bMark (v i)) P) ≤ D₁)
    (hw : ∀ e ∈ P.support, m ≤ ordinary e.some ∧ ordinary e.some ≤ m+w) :
    (p-1)*L ≤ (p-1)*(r*D₁ + floors (p^d) t r*D₀) + (r/p^d)*p*w := by
  let f := algebraMap K (AlgebraicClosure K)
  have hc := charts_exist (hv.map f) hd r
  have hp : 2 ≤ p^d := (Fact.out : p.Prime).two_le.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd)
  have he := support_map_of_injective P f.injective
  refine chart_degree (m:=m) hc hp (MvPolynomial.map f P) hr le_rfl ht ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun hz => hn (map_injective f f.injective (hz.trans (map_zero _).symm))
  · unfold bUses
    rw [he]
    exact hs
  · intro e hn'
    apply hh
    rwa [← mem_support_iff, ← he, mem_support_iff]
  · simpa only [degreeOf_def, degrees_map_of_injective _ f.injective] using hb
  · rintro _ ⟨i,rfl⟩
    rw [bMark_map, degreeOf_def, degrees_map_of_injective _ f.injective, ← degreeOf_def]
    exact h₁ i
  · rw [he]
    exact hw

lemma ordinary_le_weight (e : Exp) : ordinary e ≤ weight e := by
  rw [ordinary_sum, weight, Finsupp.weight_apply, Finsupp.sum]
  exact sum_le_sum fun _ _ => Nat.le_mul_of_pos_right _ (by omega)

theorem simultaneous_full_rank (v : Fin d → K) (hv : IndependentMarks p v) (hd : 1 ≤ d)
    (P : BPoly K) {r L D₀ D₁ : ℕ}
    (hr : 1 ≤ r) (ht : r < p^d) (hn : P ≠ 0) (hs : bUses r P)
    (hh : IsWeightedHomogeneous bWeight P L) (hb : degreeOf none P ≤ D₀)
    (h₁ : ∀ i, degreeOf none (aeval (bMark (v i)) P) ≤ D₁) :
    L ≤ r*(D₀+D₁) := by
  have hw (e : BExp) (he : e ∈ P.support) :
      0 ≤ ordinary e.some ∧ ordinary e.some ≤ 0+L := by
    have hl := hh (mem_support_iff.mp he)
    rw [bWeight,bWeights_apply] at hl
    have hu : ordinary e.some ≤ Finsupp.weight (fun i => i+1) e.some :=
      ordinary_le_weight e.some
    omega
  have h := simultaneous_degree v hv hd P hr (show r < (p^d)^1 by rwa [pow_one])
    hn hs hh hb h₁ hw
  rw [Nat.div_eq_of_lt ht, zero_mul, zero_mul, add_zero, floors_succ,
    show floors (p^d) 0 (r/p^d) = 0 by simp [floors],add_zero,
    ← mul_add, add_comm D₁ D₀] at h
  have hp := (Fact.out : p.Prime).two_le
  exact Nat.le_of_mul_le_mul_left h (by omega)

end ABCHeight.Interpolation
