import MovingPrimeBounds

/-! Finite residue and occurrence certificates for primes of the square
factor in r⁴+s⁴ = 2 d h². The implication from a representation to its
Gaussian residue condition is proved in the accompanying descent note. -/

namespace MovingSquarePrimes

open MovingPrimeBounds (signed)

/-- Local test for d = 1201 = 25² + 24². Both choices over 1201
and both choices of the square root of -1 at 89 fail the square test. -/
theorem obstruction_89 :
    ∀ (rootFlip coreFlip : Bool),
      let j := signed rootFlip (34 : ZMod 89)
      j^2 = -1 ∧ ((1+j)*(25-signed coreFlip 24*j))^44 = -1 := by
  decide

/-- The two core primes are 17 = 1² + 4² and 89 = 5² + 8². -/
def twoPrimeResidue {p : ℕ} (j : ZMod p) (e f : Bool) : ZMod p :=
  (1+j)*(1-signed e 4*j)*(5-signed f 8*j)

/-- For every pair of orientations of the core and either choice of local
roots, the two residue symbols have opposite signs at 41 and 113. -/
theorem opposite_signs :
    ∀ (e f a b : Bool),
      let j := signed a (9 : ZMod 41)
      let k := signed b (15 : ZMod 113)
      j^2 = -1 ∧ k^2 = -1 ∧
      ((twoPrimeResidue j e f)^20 = 1 ↔ (twoPrimeResidue k e f)^56 = -1) ∧
      ((twoPrimeResidue j e f)^20 = -1 ↔ (twoPrimeResidue k e f)^56 = 1) := by
  decide

/-- There is no common choice of the two branches for which both
nonzero quadratic characters are positive. -/
theorem no_joint_positive :
    ¬ ∃ (e f a b : Bool),
      (twoPrimeResidue (signed a (9 : ZMod 41)) e f)^20 = 1 ∧
      (twoPrimeResidue (signed b (15 : ZMod 113)) e f)^56 = 1 := by
  decide

/-- Both primes occur separately for the very same squarefree kernel,
and 89 occurs on a different represented kernel. -/
theorem individual_occurrences :
    WeightedABC.Allowed 3823 475 ∧ WeightedABC.Allowed 84549395 863521 ∧
    WeightedABC.Allowed 83 17 ∧
    (3823^4+475^4 = (3026:ℕ)*265721^2) ∧ 265721 % 41 = 0 ∧
    (84549395^4+863521^4 = (3026:ℕ)*129953071633009^2) ∧
    129953071633009 % 113 = 0 ∧
    (83^4+17^4 = (6002:ℕ)*89^2) ∧ Squarefree (3026:ℕ) ∧ Squarefree (6002:ℕ) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [WeightedABC.Allowed, Nat.Coprime, Nat.gcd, Nat.odd_iff]
  · norm_num [WeightedABC.Allowed, Nat.Coprime, Nat.gcd, Nat.odd_iff]
  · norm_num [WeightedABC.Allowed, Nat.Coprime, Nat.gcd, Nat.odd_iff]
  · change Squarefree (2*17*89 : ℕ)
    apply (Nat.squarefree_mul (by decide)).2
    exact ⟨(Nat.squarefree_mul (by decide)).2
      ⟨Nat.prime_two.prime.squarefree, (show Nat.Prime 17 by norm_num).prime.squarefree⟩,
      (show Nat.Prime 89 by norm_num).prime.squarefree⟩
  · change Squarefree (2*3001 : ℕ)
    exact (Nat.squarefree_mul (by decide)).2
      ⟨Nat.prime_two.prime.squarefree, (show Nat.Prime 3001 by norm_num).prime.squarefree⟩

end MovingSquarePrimes

#print axioms MovingSquarePrimes.obstruction_89
#print axioms MovingSquarePrimes.opposite_signs
#print axioms MovingSquarePrimes.no_joint_positive
#print axioms MovingSquarePrimes.individual_occurrences
