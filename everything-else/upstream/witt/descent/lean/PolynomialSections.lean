import PrefixStep

/-!
# From a sequence of polynomial sections to exponential length

Each energy witness is an actual nonzero polynomial. Neither its weight
bound nor a table of allowable values is assumed in this statement.
-/

open Finset Real

namespace ABCHeight.Descent.Check

/-- Only the initial recurrence and the existence and lower weights of
the normalized polynomial sections remain to be supplied by a Witt
application. The final index is `n+1`. -/
structure Sections (v : Profile) (k N : ℕ) (d : ℕ → ℝ) (n : ℕ) (ε : ℝ) : Prop where
  length : 2 ≤ n
  eps : 0 < ε
  small_eps : ε < 1/100
  last : d (n+1) = 1/ε
  initial : Initial v d n
  energy : ∀ i, 2 ≤ i → i ≤ n →
    ∃ L, Attains v k N i L ∧ (i:ℝ) * d (i+1) ≤ (∑ j ∈ range (i+1), d j) + 2*L

variable {v : Profile} {k N base n : ℕ} {f δ D B Ω ε : ℝ} {d : ℕ → ℝ}

theorem Sections.orders (q : Sections v k N d n ε) (p : Plan v k N base f δ D B Ω) : Orders v base f D B Ω (Attains v k N) d n ε := by
  refine ⟨q.length, q.eps, q.small_eps, q.last, q.initial, q.energy, ?_,
    (fun _ hx => one_rank hx), ?_, fun _ hr => p.advance hr⟩
  · intro _ h
    exact False.elim ((lt_irrefl _) h.1)
  intro i hi hb _ hx
  have hh := p.bound
  exact finite_ranks (by omega) hi hx

end ABCHeight.Descent.Check
