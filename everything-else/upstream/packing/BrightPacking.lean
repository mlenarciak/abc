import BrightLattice

/-!
# Density to extreme triples

The two outside hypotheses are explicit. The first is a bound on
lattice packing density in the l1 norm. The second is the classical
prime number theorem in prime-counting form. No abc upper estimate
is used for the construction or the large-ratio conclusion.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

/-- Algebraic form of a packing density bound in dimension N. If the
integer span of the columns of A has minimum distance at least r,
the density of balls of radius r/2 equals r^N / (N! |det A|). -/
def DensityBound (N : ℕ) (D : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N →
    ∀ A : Matrix I I ℝ, A.det ≠ 0 → ∀ r : ℝ, 0 < r →
      (∀ z : I → ℤ, z ≠ 0 → r ≤ l1 A z) →
        r ^ N ≤ D ^ N * N.factorial * |A.det|

def DensityInput (D : ℝ) : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ N : ℕ in atTop, DensityBound N (D * a)

lemma log_factorial_le (n : ℕ) :
    log n.factorial ≤ ((n : ℝ) + 1) * log n + 1 - n := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod]
  · push_cast
    exact sum_log_le n
  intro i _
  positivity

lemma factorial_bound {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, (n.factorial : ℝ) < (b * n / exp 1) ^ n := by
  have hb' : 0 < b := by linarith
  filter_upwards [absorb_log (log_pos hb),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)]
      with n he hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hf := Nat.factorial_pos n
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul hb'.ne' hn'.ne', log_exp]
  linarith [log_factorial_le n, log_pos hn]

lemma DensityBound.matrix {n : ℕ} {d b : ℝ} (h : DensityBound (n + 1) d)
    (hd : 0 < d) (hb : 0 < b)
    (hf : ((n + 1).factorial : ℝ) < (b * ((n : ℝ) + 1) / exp 1) ^ (n + 1)) :
    MatrixBound n (d * b / exp 1 * ((n : ℝ) + 1)) := by
  intro I _ _ hI A hA
  have ha := abs_pos.mpr hA
  let r := d * b / exp 1 * ((n : ℝ) + 1) * |A.det| ^ (1 / ((n : ℝ) + 1))
  have hr : 0 < r := by unfold r; positivity
  by_contra! hmin
  have hp := h I hI A hA r hr (fun z hz => (hmin z hz).le)
  have he : (|A.det| ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = |A.det| := by
    rw [← Real.rpow_mul_natCast ha.le]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity), Real.rpow_one]
  apply hp.not_gt
  calc
    _ < d ^ (n+1) * (b * ((n : ℝ) + 1) / exp 1) ^ (n+1) * |A.det| :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hf (by positivity)) ha
    _ = r ^ (n+1) := by
      unfold r
      rw [mul_pow, he, ← mul_pow]
      congr 2
      ring

theorem DensityInput.lattice {D : ℝ} (h : DensityInput D) (hD : 0 < D) :
    LatticeInput D := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have hb' : 0 < b := by linarith
  have hab : 1 < a / b := (one_lt_div hb').mpr hba
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hs.eventually (h b hb), hs.eventually (factorial_bound hab)] with n hd hf
  change DensityBound (n + 1) (D * b) at hd
  change ((n + 1).factorial : ℝ) < (a / b * ((n + 1 : ℕ) : ℝ) / exp 1) ^ (n+1) at hf
  push_cast at hf
  have hM := hd.matrix (by positivity) (by positivity) hf
  rwa [show D * b * (a / b) / exp 1 * ((n : ℝ) + 1) =
            D / exp 1 * a * ((n : ℝ) + 1) by field_simp] at hM

theorem DensityInput.family {D : ℝ} (h : DensityInput D) (hD : 0 < D)
    (hp : PrimeCountInput) : Family (2 / D) :=
  (h.lattice hD).family hD hp

theorem DensityInput.sharp (h : DensityInput packingBase)
    (hp : PrimeCountInput) : Family (exp 1.05799) := by
  have hD : 0 < packingBase := by unfold packingBase; positivity
  exact from_packing ((h.lattice hD).short hD) hp

theorem DensityInput.extreme (h : DensityInput packingBase)
    (hp : PrimeCountInput) (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (6.7889 * √(log t.c) / log (log t.c)) < (t.c : ℝ) :=
  (h.sharp hp).large_ratio (by norm_num) extreme_numerical B

theorem DensityInput.forward (h : DensityInput packingBase) (hp : PrimeCountInput)
    (K : ℝ → ℝ) (hK : ∀ s : ℝ, 1 < s → ∀ t : Triple, t.ratio s ≤ K s) :
    (exp 1.05799 : EReal) ≤ liminf
      (fun u : ℝ => ((u * log (1 / u) ^ 2 * log (K (1 + u)) : ℝ) : EReal))
      (𝓝[>] 0) :=
  (h.sharp hp).forward (exp_pos _) K hK

theorem DensityInput.inverse (h : DensityInput packingBase) (hp : PrimeCountInput)
    (s : ℝ → ℝ)
    (hs : ∀ m : ℝ, 0 < m → ∀ t : Triple, (t.H - log m) / t.R ≤ s m) :
    (exp 1.05799 : EReal) ≤ liminf
      (fun m : ℝ => ((log m * log (log m) ^ 2 * (s m - 1) : ℝ) : EReal)) atTop :=
  (h.sharp hp).inverse (exp_pos _) s hs

end BrightABC
