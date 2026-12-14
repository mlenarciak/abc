import ABCHeight.Interpolation.IndependentPowers
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharP.Frobenius

/-!
# Consecutive Frobenius powers on independent marks

The hypothesis is phrased as injectivity of the p^d sums with digits
from 0 to p-1. The proof uses the elementary bound for the number of roots.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset Polynomial
open scoped Classical

variable {K ι : Type*} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]

def labels (p : ℕ) (v : Fin d → K) (a : Fin d → Fin p) : K :=
  ∑ l, ((a l).val : K) * v l

def IndependentMarks (p : ℕ) (v : Fin d → K) : Prop :=
  Function.Injective (labels p v)

lemma labels_pow (v : Fin d → K) (a : Fin d → Fin p) (m : ℕ) :
    (labels p v a)^(p^m) = labels p (fun i => (v i)^(p^m)) a := by
  rw [← iterateFrobenius_def]
  simp only [labels, map_sum, map_mul, map_natCast]
  rfl

lemma IndependentMarks.pow {v : Fin d → K} (hv : IndependentMarks p v) (m : ℕ) :
    IndependentMarks p (fun i => (v i)^(p^m)) := by
  intro a b h
  rw [← labels_pow, ← labels_pow, ← iterateFrobenius_def, ← iterateFrobenius_def] at h
  exact hv ((iterateFrobenius K p m).injective h)

lemma IndependentMarks.of_pow {v : Fin d → K} (m : ℕ)
    (hv : IndependentMarks p (fun i => (v i)^(p^m))) : IndependentMarks p v := by
  intro a b h
  apply hv
  rw [← labels_pow, ← labels_pow, h]

private lemma frobenius_sums_zero {v : Fin d → K} {s : Finset ι}
    {b : ι → ℕ} {a : ι → K}
    (h : ∀ l, ∑ i ∈ s, a i * (v l)^(p^(b i)) = 0) (t : Fin d → Fin p) :
    ∑ i ∈ s, a i * (labels p v t)^(p^(b i)) = 0 := by
  simp only [labels_pow]
  simp only [labels, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun l _ => ?_
  simpa only [mul_sum, mul_zero] using
    (show (∑ i ∈ s, a i * ((↑(t l).val : K) * v l ^ p ^ b i)) =
       (↑(t l).val : K) * (∑ i ∈ s, a i * v l ^ p ^ b i) by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (by rw [h, mul_zero])

private lemma moore_reduced {v : Fin d → K} (hv : IndependentMarks p v)
    {s : Finset ι} {b : ι → ℕ} (hinj : Set.InjOn b s) (hb : ∀ i ∈ s, b i < d)
    {a : ι → K} (h : ∀ l, ∑ i ∈ s, a i * v l ^ p ^ b i = 0) :
    ∀ i ∈ s, a i = 0 := by
  let Q : Polynomial K := ∑ i ∈ s, C (a i) * X ^ (p ^ b i)
  have he (t : Fin d → Fin p) : Q.eval (labels p v t) = 0 := by
    simpa only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using
      frobenius_sums_zero h t
  have hp := (Fact.out : p.Prime).one_lt
  have hQ : Q = 0 := by
    by_contra hn
    let U := univ.image (labels p v)
    have hcard : U.card = p^d := by
      unfold U
      rw [card_image_of_injective _ hv, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    have hle : U.card ≤ Q.natDegree := by
      refine card_le_degree_of_subset_roots (fun x hx => ?_)
      obtain ⟨t,_,rfl⟩ := mem_image.mp (show x ∈ U from hx)
      exact (mem_roots hn).mpr (he t)
    have hu : Q.natDegree ≤ p^d - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := Nat.pow_lt_pow_right hp (hb _ hi)
      omega
    rw [hcard] at hle
    have : 0 < p^d := Nat.pow_pos (show p > 0 by omega)
    omega
  intro i hi
  have hc : Q.coeff (p^b i) = a i := by
    unfold Q
    rw [finsetSum_coeff, sum_eq_single_of_mem i hi]
    · simp
    intro j hj heq
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right fun h' => heq (hinj hj hi
      ((Nat.pow_right_injective hp) h'.symm))
  rw [← hc, hQ, coeff_zero]

lemma moore_window {v : Fin d → K} (hv : IndependentMarks p v)
    {s : Finset ι} {b : ι → ℕ} (m : ℕ)
    (hinj : Set.InjOn b s) (hb : ∀ i ∈ s, m ≤ b i ∧ b i < m+d)
    {a : ι → K} (h : ∀ l, ∑ i ∈ s, a i * v l ^ p ^ b i = 0) :
    ∀ i ∈ s, a i = 0 := by
  refine moore_reduced (hv.pow m) (b:=fun i => b i - m) ?_ ?_ ?_
  · intro i hi j hj he
    have h₁ := hb _ hi
    have h₂ := hb _ hj
    change b i - m = b j - m at he
    exact hinj hi hj (by omega)
  · intro i hi
    have h₁ := hb _ hi
    omega
  intro l
  refine Eq.trans (sum_congr rfl fun i hi => ?_) (h l)
  rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (hb i hi).1]



/-- Any d consecutive powers span all functions on the d marks. -/
theorem moore_span {v : Fin d → K} (hv : IndependentMarks p v)
    (m : ℕ) (f : Fin d → K) :
    ∃ a : Fin d → K, ∀ l, ∑ i, a i * v l ^ p ^ (m+i.val) = f l := by
  let V (i l : Fin d) := v l ^ p ^ (m+i.val)
  have hi : LinearIndependent K V := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have he (l : Fin d) : ∑ i, g i * v l ^ p ^ (m+i.val) = 0 := by
      simpa only [V, sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg l
    have hu := moore_window hv (s:=univ) (b:=fun i : Fin d => m+i.val) m
      (fun i _ j _ h => Fin.ext (Nat.add_left_cancel h))
      (fun i _ => ⟨le_self_add, Nat.add_lt_add_left i.isLt _⟩) he
    exact fun i => hu i (mem_univ i)
  have ht := hi.span_eq_top_of_card_eq_finrank' (Module.finrank_pi K).symm
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show f ∈ Submodule.span K (Set.range V) from ht.symm ▸ Submodule.mem_top)
  exact ⟨a,fun l => by simpa only [V, sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun ha l⟩

end ABCHeight.Interpolation
