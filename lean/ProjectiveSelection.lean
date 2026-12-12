import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
Projective selection with a variable sample of primes.

For rational subspaces, rk is dimension and weight is log covolume of
the corresponding intersection lattice. We isolate the consequences
of the modular rank formula and submodularity of log covolume. The
geometric derivation of the hypotheses is in Lemma 3 of Paper 21.
-/

namespace ProjectiveSelection

variable {V : Type*}

noncomputable def score (rk weight : V → ℝ) (z : ℝ) (U : V) : ℝ :=
  z * rk U - weight U

def Best (rk weight : V → ℝ) (z : ℝ) (W : V) : Prop :=
  ∀ U, score rk weight z U ≤ score rk weight z W

variable (rk weight : V → ℝ)

/-- The best subspaces form a chain even in the presence of ties. -/
theorem nested [Lattice V]
    (strict : ∀ U W, ¬ U ≤ W → rk (U ⊓ W) < rk U)
    (modular : ∀ U W, rk (U ⊓ W) + rk (U ⊔ W) = rk U + rk W)
    (submodular : ∀ U W, weight (U ⊓ W) + weight (U ⊔ W) ≤ weight U + weight W)
    {z z' : ℝ} (hz : z < z') {U W : V}
    (hu : Best rk weight z U) (hw : Best rk weight z' W) :
    U ≤ W := by
  by_contra hn
  have ha := hu (U ⊓ W)
  have hb := hw (U ⊔ W)
  have hc := mul_pos (sub_pos.mpr hz) (sub_pos.mpr (strict U W hn))
  have hd := congrArg (z' * ·) (modular U W)
  unfold score at ha hb
  linarith [submodular U W]

/-- At the center of a stable interval, a competing rank costs at
least the radius of that interval when its distance is at least one. -/
theorem margin {M z : ℝ} (hm : 0 < M) {U W : V}
    (left : Best rk weight (z - 3*M) W) (right : Best rk weight (z + 3*M) W)
    (gap : rk U + 1 ≤ rk W ∨ rk W + 1 ≤ rk U) :
    score rk weight z U + 3*M ≤ score rk weight z W := by
  have ha := left U
  have hb := right U
  unfold score at ha hb ⊢
  rcases gap with h | h
  · linarith [mul_le_mul_of_nonneg_left h hm.le]
  · linarith [mul_le_mul_of_nonneg_left h hm.le]

/-- An exchange of one prime leaves a maximizer unchanged off the
endpoint zones. This includes other subspaces of the very same rank. -/
theorem exchange [Lattice V]
    (gap : ∀ U W : V, U ≠ W →
      (rk U + 1 ≤ rk W ∨ rk W + 1 ≤ rk U) ∨
      (rk (U ⊓ W) + 1 ≤ rk W ∧ rk W + 1 ≤ rk (U ⊔ W)))
    (modular : ∀ U W, rk (U ⊓ W) + rk (U ⊔ W) = rk U + rk W)
    (submodular : ∀ U W, weight (U ⊓ W) + weight (U ⊔ W) ≤ weight U + weight W)
    (newWeight : V → ℝ)
    {M z : ℝ} (hm : 0 < M) {W : V}
    (left : Best rk weight (z - 3*M) W) (right : Best rk weight (z + 3*M) W)
    (change : ∀ U, |newWeight U - weight U| ≤ M)
    (U : V) (hne : U ≠ W) :
    score rk newWeight z U < score rk newWeight z W := by
  have step : score rk weight z U + 3*M ≤ score rk weight z W := by
    rcases gap U W hne with h | h
    · exact margin rk weight hm left right h
    · have ha := margin rk weight hm left right (Or.inl h.1)
      have hb := margin rk weight hm left right (Or.inr h.2)
      have hc := congrArg (z * ·) (modular U W)
      unfold score at ha hb ⊢
      linarith [submodular U W]
  have hu := (abs_le.mp (change U)).1
  have hw := (abs_le.mp (change W)).2
  unfold score at step ⊢
  linarith

end ProjectiveSelection
