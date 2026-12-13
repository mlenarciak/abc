module

/- Adapted from the directional statement in OpenAI's openai/math, revision
   0a7d702, Apache-2.0. The order and weight thresholds now vary by direction. -/
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound

@[expose] public section
noncomputable section
namespace ABCHeight.Asym

open OAI.NumberTheory OAI.NumberTheory.ABC ABC.Witt ABC.Vanishing ABC.Count Filter

def Start {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (u D : ℝ) (i : Fin 3) (f : WP (Fin 2) s K) : Prop :=
  Low (xWt p) ((if i = 2 then 1/4 else 1/2-u)*D) f ∧
  ∀ e : ℕ, 0 < e →
    Low xBase ((if i = 2 then ((e:ℝ)-1)/16 else (1/2-2*u)*e-1)*D) (powX p e f)

def CountInput : Prop :=
  ∀ {p s T M : ℕ} [Fact p.Prime] [NeZero s] {K : Type}
    [Field K] [CharP K p] {u D : ℝ},
    D = T * (p:ℝ)^(s-1) → u = 1/(M:ℝ) → 1000 ≤ M → s = M^2 → s^3 ≤ T →
    ∀ c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K),
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Start p u D i (pull (c i) f)

def EndOrder {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (u D : ℝ) (i : Fin 3) (f : WP (Fin 2) s K) : Prop :=
  Low (xWt p) ((if i = 2 then 1/5 else 1/2-2*u)*D) f ∧
  ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((if i = 2 then ((e:ℝ)-1)/32 else (1/2-3*u)*e-1)*D) (powX p e f)

def LineInput : Prop :=
  ∀ {s T M : ℕ} [NeZero s] {u : ℝ}, u = 1/(M:ℝ) → 1000 ≤ M → s = M^2 → s^3 + 2 ≤ T →
    ∀ᶠ p in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s K), c i * d = 1) →
        ∀ x y : W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ g, Deg (wt p) (T * (p : ℝ) ^ (s-1)) g ∧
          (∀ i, EndOrder p u (T * (p : ℝ) ^ (s-1)) i (pull (c i) g)) ∧
          waeval ![x,y] g ≠ 0

end ABCHeight.Asym
