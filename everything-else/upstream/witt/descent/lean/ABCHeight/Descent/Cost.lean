import ABCHeight.Descent.Order

/-!
# Diagonal estimates for every nonzero scalar line

The hypotheses are coefficientwise degree bounds on the actual
translated polynomial. In the conclusion a = r+2, d is the exponent
vector of X, j is the t exponent and b is the B exponent.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F]

theorem weight_uniform (d : σ →₀ ℕ) (u : ℝ) :
    Finsupp.weight (fun _ => u) d = d.degree * u := by
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,Finsupp.degree_apply,
    Nat.cast_sum,Finset.sum_mul]

theorem source_weight (d : σ →₀ ℕ) (b : ℕ) :
    Finsupp.weight source (d.optionElim b) = b - 2 * d.degree := by
  rw [source,weight_option,weight_uniform]
  ring

def Tag (M D : ℝ) (P : ZP σ F) : Prop :=
  ∀ (d : σ →₀ ℕ) (b : ℕ), d.optionElim b ∈ P.support →
    (b : ℝ) ≤ D - 2 * (M - d.degree)

theorem tag_iff (M D : ℝ) (P : ZP σ F) :
    Tag M D P ↔ Cap source (D-2*M) P := by
  constructor
  · intro h d hd
    have ht := h d.some (d none) (by simpa only [Finsupp.optionElim_some] using hd)
    have hw := source_weight d.some (d none)
    rw [Finsupp.optionElim_some] at hw
    linarith
  intro h d b hd
  have ht := h _ hd
  rw [source_weight] at ht
  linarith

def ray (w : σ → ℕ) (P : ZP σ F) (d : σ →₀ ℕ) (b j : ℕ) : F[X] :=
  line w P ((d.optionElim b).optionElim j)

theorem ray_degree (w : σ → ℕ) (P : ZP σ F) (d : σ →₀ ℕ) (b j : ℕ) :
    (ray w P d b j).natDegree ≤ (nodeMap w 0 P).natDegree := scalar_degree _ _

variable [Nontrivial F] [DecidableEq F]

/-- At c=0 the increment term has coefficient -1.
At all other labels it has coefficient a-1. -/
theorem ray_order_bound (w : σ → ℕ) (c : F) {P : ZP σ F}
    {a M D S : ℝ} (ha : 0 ≤ a) (hw : InRange w a (translate w c P))
    (h : Tag M (D-S) (translate w c P)) {d : σ →₀ ℕ} {b j : ℕ}
    (hn : ray w P d b j ≠ 0) :
    (b : ℝ) ≤ D - (S + 2*(M-d.degree)) + (a-1)*j +
      a * rootMultiplicity c (ray w P d b j) - (if c = 0 then a*j else 0) := by
  have ht := diagonal_cap w c ha hw ((tag_iff _ _ _).mp h) _ (order_member w c hn)
  unfold target at ht
  rw [weight_option,weight_option,source_weight] at ht
  unfold ray levy at *
  split <;> split at ht <;> first | contradiction | linarith

end ABCHeight.Descent.Tangent
