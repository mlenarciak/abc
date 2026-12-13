import IntegerPowers

/-!
# Integer abc

The quantified statement is below, followed by its named version in the
Iut namespace and an integer-only bound above an explicit cutoff.

The proof follows OpenAI's method with revised quantitative estimates.
The implementation under Proof/OAI is from openai/math at 0a7d702.
Neither of the upstream abc main theorem files is in this import graph.
-/

namespace IntegerABC

open ABCHeight.Direct TwoNorms.Benchmark UniqueFactorizationMonoid

/-- A single positive constant works for every primitive signed triple. -/
theorem integer_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      IsCoprime a b → a + b + c = 0 →
      ((max |a| (max |b| |c|) : ℤ) : ℝ) < C * ((radical (a * b * c) : ℤ) : ℝ) ^ (1 + ε) := by
  obtain ⟨j, hj⟩ := enough hε
  refine ⟨3 ^ tower j, by positivity, ?_⟩
  intro a b c ha hb hc hab hsum
  exact signed_uniform hε hj ha hb hc hab hsum

/-- The non-strict signed definition used in the original project. -/
theorem classicalABCInt : Iut.ClassicalABCInt := by
  intro ε hε
  obtain ⟨C, _, hC⟩ := integer_abc ε hε
  exact ⟨C, fun a b c ha hb hc hab hs => (hC a b c ha hb hc hab hs).le⟩

/-- Above the cutoff the multiplier can be taken to be one. -/
theorem integer_abc_power {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hs : a + b + c = 0)
    (h : (cutoff p q : ℤ) ≤ max |a| (max |b| |c|)) :
    (max |a| (max |b| |c|)) ^ q < (radical (a * b * c) : ℤ) ^ (p + q) :=
  signed_power hp hq ha hb hc hab hs h

#print axioms integer_abc
#print axioms classicalABCInt
#print axioms integer_abc_power
#print axioms ABCHeight.Direct.positive

end IntegerABC
