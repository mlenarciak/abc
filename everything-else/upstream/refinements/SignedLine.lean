module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   Changes implement the signed-loss interface for the effective line theorem.
   The cited upstream modules remain unchanged. -/

public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound

@[expose] public section

namespace ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open ABC.Witt ABC.Vanishing ABC.Count ABC.Effective.Line Filter

def SignedLine : Prop :=
  ∀ {ε : ℝ} {s T : ℕ} [NeZero s], 0 < ε → ε ≤ 1 / 16 →
    1/2 ≤ ε * (Real.log s + 321/125) → 10000 ≤ s → s^3 + 2 ≤ T →
    ∀ᶠ p in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1) →
        ∀ x y : ABC.Witt.W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ g, Deg (wt p) (T * (p : ℝ) ^ (s-1)) g ∧
          Loss p (501/125 * ε) (T * (p : ℝ) ^ (s-1)) ((6 - 1459/500 * ε / s * ((T : ℝ) - 2)) * (p : ℝ) ^ (s-1)) c g ∧
          waeval ![x,y] g ≠ 0

end ABCHeight.Sharp
