import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite algebraic checks for algebraic equations at a common place.
They cover the strict missing-label inequality for arbitrary permutations,
the second-moment calculation, the local height budget, and divisors.
The analytic and Diophantine steps belong to the written proof.
-/

namespace CornerPaths

open Finset

section Paths

variable {ι : Type*}

def moved (σ : ℕ → Equiv.Perm ι) (i : ι) (j : ℕ) : ι :=
  (σ (j+1)).symm (σ j i)

/-- Applying an automorphism to a block factor produces a common label
set at both endpoints. Pulling back therefore stays in the original set. -/
theorem moved_mem [DecidableEq ι] (σ : ℕ → Equiv.Perm ι)
    (s : Finset ι) (i : ι) (j : ℕ) (hi : i ∈ s)
    (h : s.image (σ j) = s.image (σ (j+1))) : moved σ i j ∈ s := by
  have hm := mem_image_of_mem (σ j) hi
  rw [h] at hm
  obtain ⟨x, hx, he⟩ := mem_image.mp hm
  rw [moved, ← (σ (j+1)).eq_symm_apply.mpr he]
  exact hx

/-- A closed path of labels cannot differ from its initial label
on exactly one transition after pulling each edge back. -/
theorem no_single (σ : ℕ → Equiv.Perm ι) (i : ι)
    (b p : ℕ) (hp : p < b) (hclose : σ 0 i = σ b i)
    (h : ∀ j < b, j ≠ p → moved σ i j = i) : moved σ i p = i := by
  have step (j : ℕ) (hj : j < b) (hne : j ≠ p) :
      σ j i = σ (j+1) i :=
    (σ (j+1)).symm_apply_eq.mp (h j hj hne)
  have left (j : ℕ) (hj : j ≤ p) : σ 0 i = σ j i := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (step j (by omega) (by omega))
  have right (j : ℕ) (h₁ : p+1 ≤ j) (h₂ : j ≤ b) :
      σ (p+1) i = σ j i := by
    induction j with
    | zero => omega
    | succ j ih =>
        by_cases he : j = p
        · rw [he]
        · exact (ih (by omega) (by omega)).trans (step j (by omega) he)
  exact (σ (p+1)).symm_apply_eq.mpr
    ((left p le_rfl).symm.trans (hclose.trans (right b hp le_rfl).symm))

/-- The nontrivial product of the label sets contains a missing path.
The acting set need not exhaust all permutations or be a product group. -/
theorem strict_count [DecidableEq ι] {Γ : Type*} [Fintype Γ] (b : ℕ)
    (s : Fin b → Finset ι) (i : ι) (σ : Γ → ℕ → Equiv.Perm ι)
    (hi : ∀ j, i ∈ s j)
    (hn : 1 < ∏ j, (s j).card)
    (hc : ∀ g, σ g 0 i = σ g b i)
    (hm : ∀ g (j : Fin b),
      (s j).image (σ g j) = (s j).image (σ g (j.val+1))) :
    (univ.image (fun g : Γ => fun j : Fin b => moved (σ g) i j)).card <
      ∏ j, (s j).card := by
  have he : ∃ p : Fin b, ∃ x ∈ s p, x ≠ i := by
    by_contra h
    have hs (p : Fin b) : s p = {i} := by
      ext x
      rw [mem_singleton]
      constructor
      · intro hx
        by_contra hne
        exact h ⟨p, x, hx, hne⟩
      · rintro rfl
        exact hi p
    simp [hs] at hn
  obtain ⟨p, x, hx, hxi⟩ := he
  let f (g : Γ) (j : Fin b) := moved (σ g) i j
  have hsub : univ.image f ⊆ Fintype.piFinset s := by
    intro y hy
    obtain ⟨g, _, rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun j =>
      moved_mem (σ g) (s j) i j (hi j) (hm g j)
  rw [← Fintype.card_piFinset]
  apply card_lt_card
  apply (ssubset_iff_of_subset hsub).mpr
  let x' (j : Fin b) := if j = p then x else i
  refine ⟨x', Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro j
    by_cases hj : j = p
    · simpa [x', hj] using hx
    · simpa [x', hj] using hi j
  · intro hy
    obtain ⟨g, _, hg⟩ := mem_image.mp hy
    have step (j : ℕ) (hj : j < b) (hne : j ≠ p.val) :
        moved (σ g) i j = i := by
      have hh : (⟨j,hj⟩ : Fin b) ≠ p := fun e => hne (congrArg Fin.val e)
      simpa [f, x', hh] using congrFun hg ⟨j,hj⟩
    have ht := no_single (σ g) i b p p.isLt (hc g) step
    have hp : moved (σ g) i p = x := by simpa [f, x'] using congrFun hg p
    exact hxi (hp.symm.trans ht)

end Paths


section Weights

variable {F ι κ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The local profile may have either sign. Differentiating a monomial
in a retained position costs at most C times the weight of the jet. -/
theorem local_budget (s : Finset ι) (a d c : ι → F) (C e b μ : F)
    (hC : 0 ≤ C) (hc : ∀ i ∈ s, -C ≤ c i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hslab : ∑ i ∈ s, c i * a i ≤ μ + e)
    (hjet : ∑ i ∈ s, d i ≤ b) :
    ∑ i ∈ s, c i * (a i - d i) ≤ μ + e + C * b := by
  have h : (∑ i ∈ s, c i * (a i - d i)) ≤
      ∑ i ∈ s, (c i * a i + C * d i) := by
    apply sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_right (hc i hi) (hd i hi)]
  rw [sum_add_distrib, ← mul_sum] at h
  exact h.trans (add_le_add hslab (mul_le_mul_of_nonneg_left hjet hC))
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The mean charges at different places add before taking any
positive part. -/
theorem sum_centers (s : Finset ι) (v : Finset κ) (c : κ → ι → F)
    (h : ∀ i ∈ s, ∑ j ∈ v, c j i = 1) :
    (∑ j ∈ v, (∑ i ∈ s, c j i) / ((s.card : F) + 1)) =
      (s.card : F) / ((s.card : F) + 1) := by
  have hh : (∑ i ∈ s, ∑ j ∈ v, c j i) = ∑ _i ∈ s, (1 : F) := sum_congr rfl h
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_comm, hh]
  simp

/-- Algebraic variance upper bound after clearing the denominator
in the uniform simplex formula. -/
theorem variance_bound (s : Finset ι) (c : ι → F) (C : F)
    (hc : ∀ i ∈ s, -C ≤ c i ∧ c i ≤ C) :
    ((s.card : F)+1)*(∑ i ∈ s, (c i)^2) - (∑ i ∈ s, c i)^2 ≤
      ((s.card : F)+1)^2 * C^2 := by
  have h : (∑ i ∈ s, (c i)^2) ≤ ∑ _i ∈ s, C^2 := by
    apply sum_le_sum
    intro i hi
    have h₁ := sub_nonneg.mpr (hc i hi).2
    have h₂ : 0 ≤ C + c i := by linarith [(hc i hi).1]
    linarith [mul_nonneg h₁ h₂]
  rw [sum_const, nsmul_eq_mul] at h
  have hcard : (0 : F) ≤ (s.card : F) + 1 := by
    exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  linarith [mul_le_mul_of_nonneg_left h hcard,
    mul_nonneg hcard (sq_nonneg C), sq_nonneg (∑ i ∈ s, c i)]

end Weights

section Divisors

variable {R S : Type*} [CommRing R] [DecompositionMonoid R]
    [CommRing S] [IsDomain S]

/-- Let a divisor d of an evaluated irreducible polynomial be a quotient
of two coprime polynomial values. Then d or its complementary divisor e
divides both values of a coprime polynomial pair.
The application evaluates integral polynomials outside a finite set
of primes. The gcd estimate for that pair is a separate theorem. -/
theorem divisor_alternative (φ : R →+* S) (F P Q : R) (d e : S)
    (hirr : Irreducible F) (hcop : IsRelPrime P Q)
    (hd : d ≠ 0) (hval : φ F = d * e) (hrep : φ P = φ Q * d) :
    (IsRelPrime P (F * Q) ∧ d ∣ φ P ∧ d ∣ φ (F * Q)) ∨
    (IsRelPrime Q P ∧ e ∣ φ Q ∧ e ∣ φ P) := by
  by_cases h : F ∣ P
  · obtain ⟨U, rfl⟩ := h
    have hu : φ Q = e * φ U := by
      apply mul_left_cancel₀ hd
      rw [mul_comm d (φ Q), ← hrep, map_mul, hval, mul_assoc]
    right
    refine ⟨hcop.symm, ⟨_, hu⟩, ?_⟩
    rw [hrep, hu, mul_assoc]
    exact dvd_mul_right _ _
  · left
    refine ⟨((hirr.isRelPrime_iff_not_dvd.mpr h).symm.mul_right hcop),
      ⟨φ Q, by rw [hrep, mul_comm]⟩, ?_⟩
    rw [map_mul, hval, mul_assoc]
    exact dvd_mul_right _ _

end Divisors

end CornerPaths

#print axioms CornerPaths.moved_mem
#print axioms CornerPaths.no_single
#print axioms CornerPaths.strict_count
#print axioms CornerPaths.local_budget
#print axioms CornerPaths.sum_centers
#print axioms CornerPaths.variance_bound
#print axioms CornerPaths.divisor_alternative
