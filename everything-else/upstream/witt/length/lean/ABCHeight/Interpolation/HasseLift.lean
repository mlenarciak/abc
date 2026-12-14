import ABCHeight.Interpolation.Hasse

/-! # Support and degree bands for Hasse coefficients -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

private def Exact (P : MP K) (e : Exp) :=
  ∀ d b : Exp, d+b ≠ e → (hasse b P).coeff d = 0

private lemma Exact.step {P : MP K} {e : Exp} (h : Exact P e) (i : ℕ) :
    Exact (P * X i) (e + Finsupp.single i 1) := by
  intro d b hne
  rw [hasse_mul_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_X']
  conv_rhs => rw [← add_zero (0 : K)]
  congr 1
  · split
    · rename_i hd
      refine h _ _ (fun he => hne ?_)
      rw [← he, tsub_add_eq_add_tsub (one_at hd), tsub_add_cancel_of_le
        ((one_at hd).trans (le_self_add))]
    · rfl
  · split
    · rename_i hb
      refine h _ _ (fun he => hne ?_)
      rw [← he, add_assoc, tsub_add_cancel_of_le (one_at hb)]
    · rfl

private lemma Exact.power {P : MP K} {e : Exp} (h : Exact P e) (i n : ℕ) :
    Exact (P * X i ^ n) (e + Finsupp.single i n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, Finsupp.single_add, ← add_assoc]
    exact ih.step i

private lemma exact_monomial (e : Exp) (a : K) : Exact (monomial e a) e := by
  induction e using Finsupp.induction₂ with
  | zero =>
    intro d b h
    rw [monomial_zero', hasse_C]
    split
    · rename_i hb
      subst b
      rw [add_zero] at h
      rw [coeff_C, ite_eq_right h.symm]
    · rfl
  | add_single i n e _ _ ih =>
    rw [monomial_add_single]
    exact ih.power i n

lemma hasse_support {P : MP K} {b d : Exp} (h : d ∈ (hasse b P).support) :
    d+b ∈ P.support := by
  by_contra hn
  apply mem_support_iff.mp h
  conv => pattern P; rw [P.as_sum]
  unfold hasse
  rw [map_sum, coeff_sum, coeff_sum]
  refine sum_eq_zero fun e he => ?_
  exact exact_monomial e _ d b (fun heq => hn (heq.symm ▸ he))

structure Bounded (r L D₀ D₁ : ℕ) (marks : Set K) (P : MP K) : Prop where
  uses : Uses r P
  upper : ∀ d ∈ P.support, weight d ≤ L
  lower : ∀ d ∈ P.support, L ≤ weight d + D₀
  shifted : ∀ c ∈ marks, ∀ d ∈ (aeval (markShift c) P).support, L ≤ weight d + D₁

namespace Bounded

variable {r L D₀ D₁ : ℕ} {marks : Set K} {P : MP K}

lemma lift (h : Bounded r L D₀ D₁ marks P) (b : Exp) :
    Bounded r (L - weight b) D₀ D₁ marks (hasse b P) := by
  constructor
  · intro d hd
    exact (Finsupp.support_mono (show d ≤ d+b from le_self_add)).trans
      (h.uses _ (hasse_support hd))
  · intro d hd
    have hu := h.upper _ (hasse_support hd)
    rw [map_add] at hu
    omega
  · intro d hd
    have hu := h.lower _ (hasse_support hd)
    rw [map_add] at hu
    omega
  · intro c hc d hd
    rw [← hasse_mark] at hd
    have hu := h.shifted _ hc _ (hasse_support hd)
    rw [map_add] at hu
    omega

lemma shrink {k : ℕ} (h : Bounded r L D₀ D₁ marks P) (hs : Uses k P) :
    Bounded k L D₀ D₁ marks P :=
  ⟨hs, h.upper, h.lower, h.shifted⟩

lemma residue (h : Bounded r L D₀ D₁ marks P) (hr : 1 ≤ r)
    {q : ℕ} {c : ℕ → K} (hc : ∀ i < q, c i ∈ marks)
    (hw : aeval (powSums q c) P ≠ 0) : L ≤ r*D₀ + q*D₁ := by
  have he := several_shifts P (fun _ => D₁) c hr h.uses h.upper h.lower
    (fun i hi => h.shifted _ (hc i hi)) hw
  simpa only [sum_const, card_range, smul_eq_mul] using he

end Bounded
end ABCHeight.Interpolation
