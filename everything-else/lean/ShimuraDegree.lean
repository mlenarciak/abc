import Mathlib

namespace ShimuraFactor

/-- Count the projective points: one infinity point plus affine pairs. -/
def countPts (p : ℕ) [NeZero p] (y d t : ZMod p) : ℕ :=
  1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun P =>
    P.2^2 = P.1^3 + 2*y*d*t*P.1^2 + d*t^2*P.1).card

theorem atThree : ∀ y d : ZMod 3, d*y^2 = 2 →
    ∀ t ∈ ([1,d*2] : List (ZMod 3)), countPts 3 y d t ∈ ([2,6] : List ℕ) := by
  decide +kernel

theorem atSeven : ∀ y d : ZMod 7, d*y^2 = 2 →
    ∀ t ∈ ([1,d*4] : List (ZMod 7)), countPts 7 y d t = 8 := by
  decide +kernel

/-- Cross-multiplied component identity. The exponents in the last conjunct
give an integer certificate that odd valuations agree, even for a nonintegral ratio. -/
theorem degreeFactors (b a h cr cp i j : ℕ)
    (hi : i ∣ 2) (hj : j ∣ cp)
    (hr : cr = 2*b ∨ cr = 4*b) (hp : cp = 2 ∨ cp = 4)
    (eqn : a*(i^2*j^2) = h*cr*cp) :
    b*h ≤ 8*a ∧ a ≤ 16*(b*h) ∧
    ∃ k l : ℕ, a*2^k = (b*h)*2^l := by
  have twoDiv (v : ℕ) (hv : v ∣ 2) : v = 1 ∨ v = 2 := by
    have := Nat.le_of_dvd (by decide : 0 < 2) hv
    interval_cases v <;> norm_num at *
  have fourDiv (v : ℕ) (hv : v ∣ 4) : v = 1 ∨ v = 2 ∨ v = 4 := by
    have := Nat.le_of_dvd (by decide : 0 < 4) hv
    interval_cases v <;> norm_num at *
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i = 2^k := by
    rcases twoDiv i hi with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, j = 2^l := by
    have h4 : j ∣ 4 := hj.trans (by rcases hp with rfl | rfl <;> decide)
    rcases fourDiv j h4 with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, cr = b*2^u := by
    rcases hr with h' | h'
    · exact ⟨1,by simpa [Nat.mul_comm] using h'⟩
    · exact ⟨2,by simpa [Nat.mul_comm] using h'⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ, cp = 2^v := by
    rcases hp with h' | h'
    · exact ⟨1,h'⟩
    · exact ⟨2,h'⟩
  have four : j ∣ 4 := hj.trans (by rcases hp with rfl | rfl <;> decide)
  refine ⟨?_,?_,2*k+2*l,u+v,?_⟩
  · rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;>
      rcases twoDiv i hi with rfl | rfl <;>
      rcases fourDiv j four with rfl | rfl | rfl
    all_goals first | (norm_num at hj) <;> done | (ring_nf at eqn ⊢; omega)
  · rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;>
      rcases twoDiv i hi with rfl | rfl <;>
      rcases fourDiv j four with rfl | rfl | rfl
    all_goals first | (norm_num at hj) <;> done | (ring_nf at eqn ⊢; omega)
  · rw [hk,hl,hu,hv] at eqn
    simpa [pow_add, Nat.mul_comm 2 k, Nat.mul_comm 2 l, pow_mul, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using eqn

/-- Exact odd-prime valuation formula for the two positive degrees. -/
theorem oddPrimeValuation (b a h cr cp i j ℓ : ℕ)
    (hb : 0 < b) (ha : 0 < a) (hh : 0 < h) (prime : ℓ.Prime) (odd : ℓ ≠ 2)
    (hi : i ∣ 2) (hj : j ∣ cp)
    (hr : cr = 2*b ∨ cr = 4*b) (hp : cp = 2 ∨ cp = 4)
    (eqn : a*(i^2*j^2) = h*cr*cp) :
    a.factorization ℓ = b.factorization ℓ + h.factorization ℓ := by
  obtain ⟨k,l,heq⟩ := (degreeFactors b a h cr cp i j hi hj hr hp eqn).2.2
  have large : 2 < ℓ := lt_of_le_of_ne prime.two_le (Ne.symm odd)
  have noDiv : ¬ ℓ ∣ 2 := fun hd => (not_le_of_gt large) (Nat.le_of_dvd (by decide) hd)
  have zero := Nat.factorization_eq_zero_of_not_dvd noDiv
  have vals := congrArg (fun n : ℕ => n.factorization ℓ) heq
  simpa [Nat.factorization_mul, ha.ne', hb.ne', hh.ne', Nat.factorization_pow, zero] using vals

#print axioms oddPrimeValuation
#print axioms atThree
#print axioms atSeven
#print axioms degreeFactors
end ShimuraFactor
