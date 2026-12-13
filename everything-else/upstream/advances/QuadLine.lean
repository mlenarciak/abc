module

/- Adapted from the directional statement in OpenAI's openai/math, revision
   0a7d702, Apache-2.0. The order and weight thresholds now vary by direction. -/
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound

@[expose] public section
noncomputable section
namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC ABC.Witt ABC.Vanishing ABC.Count Filter

def first (i : Fin 3) (u α D : ℝ) :=
  (if i=2 then α else 1/2-u)*D

def base (i : Fin 3) (u t D : ℝ) (e : ℕ) :=
  (if i=2 then ((e:ℝ)-1)*t+((e:ℝ)-2)/14 else (1/2-2*u)*e-1)*D

def Start {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (u t α D : ℝ) (i : Fin 3) (f : WP (Fin 2) s K) : Prop :=
  Low (xWt p) ((if i = 2 then α else 1/2-u)*D) f ∧
  ∀ e : ℕ, 0 < e →
    Low xBase ((if i = 2 then ((e:ℝ)-1)*t+((e:ℝ)-2)/14 else (1/2-2*u)*e-1)*D) (powX p e f)

def Compatible {p s : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K)) : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) (W p s K),
    A * B = 1 ∧ (A * c 0) 0 1 = 0 ∧ (A * c 1) 1 1 = 0

def CountInput : Prop :=
  ∀ {p s T k : ℕ} [Fact p.Prime] [NeZero s] {K : Type}
    [Field K] [CharP K p] {u t α D : ℝ},
    D = T * (p:ℝ)^(s-1) → u = 1/(s:ℝ) → 10^16 ≤ s →
    (k:ℝ)-1 ≤ Real.log s → Real.log s ≤ k →
    α = 1/6-Real.log (4*k)/(6*Real.log s) → t = Real.log k/(6*(k:ℝ)) →
    s^3 ≤ T → 2*k ≤ p →
    ∀ c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K), Compatible c →
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Start p u t α D i (pull (c i) f)

def EndOrder {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (u t α D : ℝ) (i : Fin 3) (f : WP (Fin 2) s K) : Prop :=
  Low (xWt p) ((if i = 2 then α-u else 1/2-2*u)*D) f ∧
  ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((if i = 2 then ((e:ℝ)-1)*t+((e:ℝ)-2)*(1/14-t/2) else (1/2-3*u)*e-1)*D) (powX p e f)

def LineInput : Prop :=
  ∀ {s T k : ℕ} [NeZero s] {u t α : ℝ}, u = 1/(s:ℝ) → 10^16 ≤ s →
    (k:ℝ)-1 ≤ Real.log s → Real.log s ≤ k →
    α = 1/6-Real.log (4*k)/(6*Real.log s) → t = 2*Real.log k/(13*(k:ℝ)) →
    s^3 + 2 ≤ T →
    ∀ᶠ p in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K)), Compatible c →
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s K), c i * d = 1) →
        ∀ x y : W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ g, Deg (wt p) (T * (p : ℝ) ^ (s-1)) g ∧
          (∀ i, EndOrder p u t α (T * (p : ℝ) ^ (s-1)) i (pull (c i) g)) ∧
          waeval ![x,y] g ≠ 0

end ABCHeight.Quad
