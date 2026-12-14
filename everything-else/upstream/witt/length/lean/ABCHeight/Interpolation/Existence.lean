import ABCHeight.Interpolation.LowCoordinates
import Mathlib.FieldTheory.Perfect

/-! # Existence of the required charts over an infinite perfect field -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]

lemma eval_expansion {r N : ℕ} {P : MP K} (hs : Uses r P)
    {F G : ℕ → MP K} (he : ∀ i < r, F i = expand N (G i)) :
    aeval F P = expand N (aeval G P) := by
  rw [P.as_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun e hd => ?_
  rw [aeval_monomial, aeval_monomial, map_mul, show algebraMap K (MP K) = C from rfl, expand_C]
  congr 1
  unfold Finsupp.prod
  rw [map_prod]
  refine prod_congr rfl fun i hi => ?_
  change F i ^ e i = expand N ((G i)^e i)
  rw [he _ (mem_range.mp (hs e hd hi)),map_pow]

lemma chart_lift [Infinite K] {v : Fin d → K} (hv : IndependentMarks p v) (hd : 1 ≤ d)
    {marks : Set K} (r : ℕ) (hm : ∀ i, v i ^ p^(r+r) ∈ marks) :
    ∃ N F c, Chart marks r (r / p^d) p N F c := by
  obtain ⟨x,W,hW,hw⟩ := independent_high hv hd r
  let c := twist p (r+r) (v ∘ x)
  let N := p^r
  choose Z hZ using (show ∀ i, i < r/p^d →
      ∃ Z : MP K, (∀ e ∈ Z.support, p*ordinary e ≤ N) ∧
        aeval W Z = expand N (powSums (r-r/p^d) c i) from
    fun _ hi => low_coordinate hv hi hw)
  let F (i : ℕ) : MP K := if hi : i < r/p^d then Z i hi else X i ^ N
  refine ⟨N,F,c,⟨pow_pos (Fact.out : p.Prime).pos _,fun i _ => hm (x i),
    fun i hi _ => dite_eq_right (not_lt.mpr hi),?_,?_⟩⟩
  · intro i hi
    rw [show F i = Z i hi from dite_eq_left hi]
    exact (hZ i hi).1
  intro P hs hn he
  apply hW _ hn
  rw [compose_eval]
  have hev : ∀ i < r, aeval W (F i) = expand N (powSums (r-r/p^d) c i) := by
    intro i hi
    by_cases hlt : i < r/p^d
    · rw [show F i = Z i hlt from dite_eq_left hlt]
      exact (hZ _ hlt).2
    rw [show F i = X i ^ N from dite_eq_right hlt, map_pow, aeval_X,
      hw i (mem_Ico.mpr ⟨le_of_not_gt hlt,hi⟩)]
    simpa only [Nat.sub_zero, pow_zero, one_mul] using
      (powSums_twist (p:=p) (q:=r-r/p^d) (b:=0) (i:=i) (j:=i) (r:=r)
        (v ∘ x) (Nat.zero_le r) (by simp))
  rw [eval_expansion hs hev, he, map_zero]

theorem charts_exist [Infinite K] [PerfectRing K p] {v : Fin d → K}
    (hv : IndependentMarks p v) (hd : 1 ≤ d) (R : ℕ) :
    Charts (Set.range v) p (p^d) R := by
  intro r _ _
  let u (i : Fin d) := (iterateFrobeniusEquiv K p (r+r)).symm (v i)
  have he (i : Fin d) : u i ^ p^(r+r) = v i :=
    (iterateFrobeniusEquiv K p (r+r)).apply_symm_apply _
  have hu : IndependentMarks p u := IndependentMarks.of_pow (r+r) (by
    rw [show (fun i => u i ^ p^(r+r)) = v from funext he]
    exact hv)
  exact chart_lift hu hd r (fun i => ⟨i,(he i).symm⟩)

end ABCHeight.Interpolation
