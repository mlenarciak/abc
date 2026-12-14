import ABCHeight.Descent.Prefix

/-!
# Ordinary slot indexing and the profile of a leading monomial
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

def exponent (e : ℕ →₀ ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => e i

def cumulative (e : ℕ →₀ ℕ) (i : ℕ) : ℝ := wt (lower i e)

lemma lower_zero (e : ℕ →₀ ℕ) : lower 0 e = 0 := by
  ext i
  have hh : ¬((2+i:ℕ):ℝ) ≤ 0 := by exact_mod_cast (show ¬2+i ≤ 0 by omega)
  exact Finsupp.filter_apply_neg _ e hh

lemma lower_one (e : ℕ →₀ ℕ) : lower 1 e = 0 := by
  ext i
  have hh : ¬((2+i:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show ¬2+i ≤ 1 by omega)
  exact Finsupp.filter_apply_neg _ e hh

lemma lower_add (e : ℕ →₀ ℕ) (i : ℕ) :
    lower (i+2:ℕ) e = lower (i+1:ℕ) e + Finsupp.single i (e i) := by
  ext j
  have h₁ : (((2+j:ℕ):ℝ) ≤ ((i+1:ℕ):ℝ)) ↔ j < i := by
    exact_mod_cast (show 2+j ≤ i+1 ↔ j < i by omega)
  have h₂ : (((2+j:ℕ):ℝ) ≤ ((i+2:ℕ):ℝ)) ↔ j ≤ i := by
    exact_mod_cast (show 2+j ≤ i+2 ↔ j ≤ i by omega)
  simp only [lower,Finsupp.filter_apply,Finsupp.add_apply,Finsupp.single_apply,h₁,h₂]
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [ite_eq_left hj.le,ite_eq_left hj,ite_eq_right (Ne.symm hj.ne),add_zero]
  · simp
  rw [ite_eq_right hj.not_ge,ite_eq_right hj.not_gt,ite_eq_right hj.ne,add_zero]

lemma cumulative_start (e : ℕ →₀ ℕ) : cumulative e 0 = 0 := by
  rw [cumulative,Nat.cast_zero,lower_zero,wt,map_zero]

lemma cumulative_step (e : ℕ →₀ ℕ) (i : ℕ) :
    cumulative e (i+1) - cumulative e i = ((i:ℝ)+1)*exponent e i := by
  cases i with
  | zero =>
    rw [cumulative,cumulative_start,Nat.cast_one,lower_one,wt,map_zero,exponent]
    ring
  | succ i =>
    rw [cumulative,cumulative,lower_add,wt_add,add_sub_cancel_left,wt,
      Finsupp.weight_single,nsmul_eq_mul,exponent]
    push_cast
    ring

variable {F : Type*} [Field F] {s : Finset F} {D : F → ℝ} {r : ℕ}
    {L : ℝ} {P : ZP ℕ F}

lemma Admissible.support_bound (ha : Admissible s D r L P) {e : ℕ →₀ ℕ}
    (he : e ∈ (pack P).support) : ∀ i ∈ e.support, 2+i ≤ r :=
  range_packed.mp ha.range _ he

lemma Admissible.full_weight (ha : Admissible s D r L P) {e : ℕ →₀ ℕ}
    (he : e ∈ (pack P).support) : cumulative e r = wt e := by
  have hh : lower r e = e := by
    ext i
    by_cases hi : i ∈ e.support
    · exact Finsupp.filter_apply_pos _ _ (by exact_mod_cast ha.support_bound he i hi)
    simp [lower,Finsupp.filter_apply,Finsupp.notMem_support_iff.mp hi]
  rw [cumulative,hh]

end ABCHeight.Descent.Tangent
