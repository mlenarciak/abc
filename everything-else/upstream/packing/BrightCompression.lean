import BrightFinite
import BrightRate
import BrightKL

/-! Spherical bounds with polynomial coordinate blocks and a common scalar. -/
noncomputable section
namespace BrightABC.Compress
open Filter Real

variable {J : Type} [Fintype J]

theorem block (w : Weight) (j : J → ℕ)
    (Y : J → Polynomial ℝ) (hY : ∀ i, (Y i).natDegree ≤ j i)
    {a ρ : J → ℝ} (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < ρ i)
    (hs : ∀ i, ρ i ^ 2 * (1 + 2 * a i) ^ 2 < 4 * a i * (1 + a i)) :
    BlockBound (fun i t => (Y i).eval t) ρ (rate w j a) := by
  intro b hb ε L δ hε hL hδ
  have hc : 0 < ε + L + ∑ i, b i := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hb i).le
    positivity
  filter_upwards [eventually_all.mpr fun i => Harmonic.kl (ha i) (hr i) (hs i),
    eventually_rate w j a hε hc hδ] with n he hn
  choose P hP h1 hu using he
  intro I W _ _ hI z B hne hB hg ho
  let u : J → W → I → ℝ := fun i x k => (Y i).eval (z x k)
  apply hn _ (fun i => (P i).natDegree) hP
  rw [← hI]
  exact finite_code hε hL w z j _ Y P hY (fun _ => le_rfl) h1 u (fun _ _ _ => rfl)
    hne b ρ hb (fun i => (hr i).le) B hB hg ho
    (fun i => (hu i I W hI (u i) (hne i)).1)
    (fun i => (hu i I W hI (u i) (hne i)).2)

end BrightABC.Compress
