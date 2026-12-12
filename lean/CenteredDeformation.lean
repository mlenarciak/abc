import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite steps in "Counting large triples by local deformation".

This file proves the choice of gap among several slopes, the polynomial degree
budget in the local deformation, and the rank decrease used to recover small
integral transverse equations. The analytic flow, interpolation estimates,
multiplier ideal and height arguments are outside this file.
-/

namespace CenteredDeformation

open Module

section Gap

private theorem close_at_one_shift (a b i j ρ σ E : ℤ)
    (hne : i ≠ j) (hsep : E ≤ σ - ρ)
    (hl : a + ρ * i ≤ b + ρ * j)
    (hu : b + ρ * j < a + ρ * i + E)
    (hl' : a + σ * i ≤ b + σ * j)
    (hu' : b + σ * j < a + σ * i + E) : False := by
  have hpos : 0 ≤ σ - ρ := by omega
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := Int.mul_nonneg hpos (show 0 ≤ j - i - 1 by omega)
    linarith
  · have hh := Int.mul_nonneg hpos (show 0 ≤ i - j - 1 by omega)
    linarith

/-- Among more shifts than ordered pairs of finite valuations, with
shifts spaced by at least the requested gap, one minimum is isolated. -/
theorem exists_isolated_minimum {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (a i : ι → ℤ) (ρ : Fin n → ℤ) (E : ℤ)
    (hi : Function.Injective i)
    (hcard : Fintype.card ι * Fintype.card ι < n)
    (hsep : ∀ s t, s < t → E ≤ ρ t - ρ s) :
    ∃ t k, ∀ l, k ≠ l → a k + ρ t * i k + E ≤ a l + ρ t * i l := by
  classical
  by_contra h
  push Not at h
  have bad (t : Fin n) : ∃ w : ι × ι,
      w.1 ≠ w.2 ∧ a w.1 + ρ t * i w.1 ≤ a w.2 + ρ t * i w.2 ∧
        a w.2 + ρ t * i w.2 < a w.1 + ρ t * i w.1 + E := by
    obtain ⟨k, _, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun l => a l + ρ t * i l) Finset.univ_nonempty
    obtain ⟨l, hne, hlt⟩ := h t k
    exact ⟨(k,l), hne, hmin l (Finset.mem_univ _), hlt⟩
  choose w hw using bad
  have hlt (s t : Fin n) (hst : s < t) (he : w s = w t) : False := by
    have hu := hw t
    rw [← he] at hu
    exact close_at_one_shift _ _ _ _ _ _ _
      (hi.ne (hw s).1) (hsep s t hst) (hw s).2.1 (hw s).2.2 hu.2.1 hu.2.2
  have hw' : Function.Injective w := by
    intro s t hst
    rcases lt_trichotomy s t with h | h | h
    · exact (hlt s t h hst).elim
    · exact h
    · exact (hlt t s h hst.symm).elim
  have hf := Fintype.card_le_of_injective w hw'
  rw [Fintype.card_fin, Fintype.card_prod] at hf
  exact Nat.not_lt_of_ge hf hcard

end Gap

section Rank

variable {𝕜 P V E Q : Type*} [Field 𝕜]
  [AddCommGroup P] [Module 𝕜 P] [FiniteDimensional 𝕜 P]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup Q] [Module 𝕜 Q]

/-- Let V be the kernel of evaluations at degree 2D and W the span of
the small equations. At the points where their derivatives vanish, the
map d of V to restricted differentials kills W. Multiplication by a
transverse G embeds small-degree evaluations via the product rule. -/
theorem transverse_rank (W : Submodule 𝕜 V)
    (ev : P →ₗ[𝕜] E) (mulG : P →ₗ[𝕜] V)
    (diag : E →ₗ[𝕜] Q) (d : V →ₗ[𝕜] Q)
    (hdiag : Function.Injective diag)
    (hzero : W ≤ LinearMap.ker d)
    (hprod : d.comp mulG = diag.comp ev) :
    finrank 𝕜 (LinearMap.range ev) + finrank 𝕜 W ≤ finrank 𝕜 V := by
  have keq : LinearMap.ker (diag.comp ev) = LinearMap.ker ev := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply,
      ← map_zero diag, hdiag.eq_iff]
  have h1 := (diag.comp ev).finrank_range_add_finrank_ker
  rw [keq, ← hprod] at h1
  have h2 := ev.finrank_range_add_finrank_ker
  have h3 := d.finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono hzero
  have h5 := Submodule.finrank_mono (LinearMap.range_comp_le_range mulG d)
  omega

/-- The arithmetic sieve loses at least three quarters of its old
evaluation rank on the subset where no small transverse cut was found. -/
theorem bad_rank_quarter (W : Submodule 𝕜 V)
    (ev : P →ₗ[𝕜] E) (mulG : P →ₗ[𝕜] V)
    (diag : E →ₗ[𝕜] Q) (d : V →ₗ[𝕜] Q)
    (hdiag : Function.Injective diag)
    (hzero : W ≤ LinearMap.ker d)
    (hprod : d.comp mulG = diag.comp ev)
    (C b b' : ℕ)
    (hdilate : b' ≤ C * finrank 𝕜 (LinearMap.range ev))
    (hheight : 4 * C * (finrank 𝕜 V - finrank 𝕜 W) ≤ b) :
    4 * b' ≤ b := by
  have he := transverse_rank W ev mulG diag d hdiag hzero hprod
  have hs : finrank 𝕜 (LinearMap.range ev) ≤ finrank 𝕜 V - finrank 𝕜 W := by omega
  calc
    4 * b' ≤ 4 * (C * finrank 𝕜 (LinearMap.range ev)) :=
      Nat.mul_le_mul_left 4 hdilate
    _ = 4 * C * finrank 𝕜 (LinearMap.range ev) := by rw [Nat.mul_assoc]
    _ ≤ 4 * C * (finrank 𝕜 V - finrank 𝕜 W) := Nat.mul_le_mul_left _ hs
    _ ≤ b := hheight

end Rank

section Degree

/-- With E=floor(A/(10r²)), the common denominator power q=ceil(K/E)
costs at most 40 r² K/A. The assumptions allow the stated rounding. -/
theorem denominator_power (r A K E q : ℕ)
    (hr : 0 < r) (ha : 100 * r ^ 2 ≤ A) (hak : A ≤ K)
    (he : E = A / (10 * r ^ 2)) (hq : q * E ≤ K + E) :
    q * A ≤ 40 * r ^ 2 * K := by
  have hp : 0 < 10 * r ^ 2 := by positivity
  have h₁ : E * (10 * r ^ 2) ≤ A := he ▸ Nat.div_mul_le_self A _
  have h₂ : A < 10 * r ^ 2 * (E + 1) := he ▸ Nat.lt_mul_div_succ A hp
  have h₃ : A ≤ E * (20 * r ^ 2) := by linarith
  have hek : E ≤ K :=
    le_trans (Nat.le_mul_of_pos_right E hp) (h₁.trans hak)
  calc
    q * A ≤ q * (E * (20 * r ^ 2)) := Nat.mul_le_mul_left q h₃
    _ = (q * E) * (20 * r ^ 2) := by ring
    _ ≤ (2 * K) * (20 * r ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = 40 * r ^ 2 * K := by ring

/-- The degree of each retained numerator after reduction in the
displacement variable is bounded linearly in the target precision K.
t is the summed excess cost of terms retained on a particular path. -/
theorem path_degree (r A K E q t : ℕ)
    (hr : 0 < r) (ha : 100 * r ^ 2 ≤ A) (hak : A ≤ K)
    (he : E = A / (10 * r ^ 2)) (hq : q * E ≤ K + E)
    (ht : t * A ≤ K) :
    2 * K + q * (64 * r * A + r * A) + t * (64 * r * A + A) ≤
      10 ^ 6 * (r + 1) ^ 3 * K := by
  have hv := denominator_power r A K E q hr ha hak he hq
  calc
    _ = 2 * K + 65 * r * (q * A) + (64 * r + 1) * (t * A) := by ring
    _ ≤ 2 * K + 65 * r * (40 * r ^ 2 * K) + (64 * r + 1) * K :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _)
        (Nat.mul_le_mul_left _ ht)
    _ = (2600 * r ^ 3 + 64 * r + 3) * K := by ring
    _ ≤ 10 ^ 6 * (r + 1) ^ 3 * K := Nat.mul_le_mul_right _ (by nlinarith)

end Degree

end CenteredDeformation

#print axioms CenteredDeformation.exists_isolated_minimum
#print axioms CenteredDeformation.transverse_rank
#print axioms CenteredDeformation.bad_rank_quarter
#print axioms CenteredDeformation.denominator_power
#print axioms CenteredDeformation.path_degree
