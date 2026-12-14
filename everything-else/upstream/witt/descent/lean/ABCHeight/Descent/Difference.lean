import ABCHeight.Descent.Cap

/-!
# Signed costs for ordinary and pointed increments
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {F σ : Type*} [CommRing F]
variable {w : σ → ℝ} {a : ℝ} {B t u : MP σ F}

/-- The degree gain from a pointed increment includes at least one
copy of the distinguished difference variable, at cost 1-a. -/
lemma Cap.difference (hB : Cap w 1 B) (ht : Cap w (1-a) t)
    (ha : 0 ≤ a) (n : ℕ) : Cap w (n - a) ((B+t)^n-B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,sub_self]; apply Cap.zero
  | succ n ih =>
    rw [show (B+t)^(n+1)-B^(n+1) = t*(B+t)^n+B*((B+t)^n-B^n) by
      rw [pow_succ,pow_succ]; ring]
    have hn : Cap w n ((B+t)^n) := by
      simpa only [nsmul_eq_mul,mul_one] using (hB.add (ht.mono (by linarith))).pow n
    exact ((ht.mul hn).mono (by push_cast; linarith)).add ((hB.mul ih).mono (by push_cast; linarith))

def levy [DecidableEq F] (a : ℝ) (c : F) : ℝ := if c = 0 then 0 else a

lemma Cap.correct [DecidableEq F] (c : F) (hB : Cap w 1 B)
    (ht : Cap w (1-levy a c) t) (hu : Cap w (-a) u) (ha : 0 ≤ a)
    {n : ℕ} (hn : (n : ℝ) + 2 ≤ a) :
    Cap w (-2) (C c*((B+t)^n-B^n) + u*(B+t)^n) := by
  have hc : 0 ≤ levy a c := by unfold levy; split <;> first | exact ha | exact le_rfl
  have hp : Cap w n ((B+t)^n) := by
    simpa only [nsmul_eq_mul,mul_one] using (hB.add (ht.mono (by linarith))).pow n
  refine Cap.add ?_ ((hu.mul hp).mono (by linarith))
  by_cases hz : c = 0
  · rw [hz,map_zero,zero_mul]; apply Cap.zero
  simp only [levy,hz,↓reduceIte] at ht
  exact ((hB.difference ht ha n).const_mul c).mono (by linarith)

end ABCHeight.Descent.Tangent
