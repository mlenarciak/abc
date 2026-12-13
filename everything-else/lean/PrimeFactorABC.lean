import Iut.Abc.Classical

/-!
The uniform integer inequality in the prime-factor-product convention.
The hypothesis is the type of `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
at openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1 after unfolding
`OAI.NumberTheory.ABC.radical`.
-/
namespace PrimeFactorABC

def Uniform : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

theorem pairwise {a b c : ℕ} (h : Nat.Coprime a b) (hs : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := hs ▸ Nat.coprime_self_add_right.mpr h
  have hbc : Nat.Coprime b c := hs ▸ Nat.coprime_add_self_right.mpr h.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact False.elim (hxy rfl) | assumption | exact h.symm | exact hac.symm | exact hbc.symm

theorem classicalABC (h : Uniform) : Iut.ClassicalABC := by
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, ?_⟩
  intro a b c ha hb hab hs
  rw [Nat.radical_eq_prod_primeFactors]
  exact (hK a b c ha hb (by omega) (pairwise hab hs) hs).le

theorem classicalABCInt (h : Uniform) : Iut.ClassicalABCInt :=
  Iut.classicalABCInt_of_nat (classicalABC h)

#print axioms classicalABC
#print axioms classicalABCInt

end PrimeFactorABC
