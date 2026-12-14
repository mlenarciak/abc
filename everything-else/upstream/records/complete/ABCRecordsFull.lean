import ABCRecords
import OAI.NumberTheory.Transcendence.Exponential.FourExponentials

/-!
The four exponentials theorem is imported only here. This file closes
the named premise in the separate proof of uniqueness and ties.
-/
namespace ABCHeight.Direct.Records
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective TwoNorms.Benchmark

theorem four : Four :=
  OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture

#print axioms four

/-- Every m has one winning numerical pair. The two addends need
not be determined by the pair. -/
theorem prescribed {m : ℕ} (hm : 0 < m) :
    ∃! pair : ℕ × ℕ, ∃ t, adjustedBest m t ∧ (supportSize t,t.2.2) = pair :=
  adjusted_unique four hm

/-- The largest ordinary quality occurs at exactly one numerical pair. -/
theorem quality_winner :
    ∃! pair : ℕ × ℕ, ∃ t, qualityRecord t ∧ (supportSize t,t.2.2) = pair :=
  unique_quality_record four

theorem equal_quality {t u : RawTriple}
    (ht : Admissible t) (hu : Admissible u) (he : quality t = quality u) :
    (supportSize t,t.2.2) = (supportSize u,u.2.2) :=
  same_quality four ht hu he

/-- The assertion also applies to a tie below the maximum. -/
theorem tie {s : ℝ} (hs : 1 < s) (hn : ∀ n : ℕ, s ≠ n)
    {t u : RawTriple} (ht : Admissible t) (hu : Admissible u)
    (hdiff : Ties.pair t ≠ Ties.pair u) (e : ratio (s-1) t = ratio (s-1) u) :
    Transcendental ℚ s ∧ Transcendental ℚ (ratio (s-1) t) ∧
      ∀ v, Admissible v → ratio (s-1) v = ratio (s-1) t →
        Ties.pair v = Ties.pair t ∨ Ties.pair v = Ties.pair u :=
  Ties.classify four hs hn ht hu hdiff e

/-- The least exponent, a certified strict lower bound, a finite
search range, transcendence, and unique optimizing pair. -/
theorem inverse {m : ℕ} (hm : 0 < m) :
    ∃ s : ℝ, 1 + Dyadic.gap m < s ∧ Transcendental ℚ s ∧
      (∀ r : ℝ, (∀ v, Admissible v → (v.2.2:ℝ) ≤ m * (supportSize v:ℝ)^r) ↔ s ≤ r) ∧
      (∃ t ∈ candidates (3^tower (smallest (Dyadic.gap m))),
        globalBest (s-1) t ∧ ratio (s-1) t = m) ∧
      ∃! pair : ℕ × ℕ, ∃ t, Admissible t ∧ adjusted m t = s ∧ Ties.pair t = pair := by
  obtain ⟨t,ht⟩ := adjusted_attained hm
  obtain ⟨v,hv⟩ := maximizing_score hm ht
  have h := adjusted_transcendental hm ht.1 (adjusted_gt hm ht)
  refine ⟨adjusted m t,Dyadic.lower hm ht,h,least_adjusted hm ht,
    ⟨t,((Dyadic.finite hm).mp ht).1,v,hv⟩,
    Ties.pair t,⟨t,ht.1,rfl,rfl⟩,?_⟩
  rintro _ ⟨u,hu,he,rfl⟩
  have hu' : adjustedBest m u := ⟨hu, by rw [he]; exact ht.2⟩
  exact (prescribed hm).unique ⟨u,hu',rfl⟩ ⟨t,ht,rfl⟩

#print axioms prescribed
#print axioms quality_winner
#print axioms equal_quality
#print axioms tie
#print axioms inverse

end ABCHeight.Direct.Records
