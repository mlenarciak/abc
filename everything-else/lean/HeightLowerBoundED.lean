import Mathlib.Tactic

/-!
# Elementary height lower bound on E_D : Y^2 = X^3 + D^2 X and 2-isogeny to E'_d

Formalizes the two algebraic pillars that eliminate the unspecified Uniform Mordell
exponent `b` from Round 135's `power-rows` theorem (and extend it to all `k ≥ 1`,
odd and even, via Heath-Brown 1994 Theorem 1):

1. For every squarefree `D > 0` and positive integers `m, n`, if `D * m * n * (m^2 + n^2)`
   is a square, then `D ∣ m * n * (m^2 + n^2)` and hence `D ≤ 2 * (max m n)^4`.
   Combined with the `D`-independent duplication height sandwich, this gives the uniform
   elementary canonical height lower bound `2 h_hat(R) ≥ (1/4) log D - (19/12) log 2`
   for every non-torsion rational point on `E_D`.

2. For `D = 2 * d`, the explicit 2-isogeny `(x, y) ↦ ((x^2 + D^2)/(4x), y(x^2 - D^2)/(8x^2))`
   maps `E_{2d} : y^2 = x^3 + (2d)^2 x` onto the congruent number curve
   `E'_d : Y^2 = X^3 - d^2 X`.
-/

namespace HeightLowerBoundED

/-- If `D` is squarefree and `D * k` is a square, then `D ∣ k`. -/
theorem squarefree_dvd_of_isSquare_mul {D k : ℕ} (hD : Squarefree D)
    (hsq : IsSquare (D * k)) : D ∣ k := by
  have hD0 : D ≠ 0 := hD.ne_zero
  rcases hsq with ⟨u, hu⟩
  have hDu : D ∣ u := by
    by_cases hu0 : u = 0
    · subst hu0; exact dvd_zero D
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q m hq hqm
    rcases m with _ | _ | m
    · simp
    · rw [pow_one] at hqm ⊢
      have hqu2 : q ∣ u ^ 2 := by
        rw [pow_two, ← hu]; exact dvd_mul_of_dvd_left hqm k
      exact hq.dvd_of_dvd_pow hqu2
    · exfalso
      have hq2 : q * q ∣ D := dvd_trans (by rw [← pow_two]; exact pow_dvd_pow q (by omega)) hqm
      exact hq.not_isUnit (hD q hq2)
  rcases hDu with ⟨v, rfl⟩
  have hk : k = D * v ^ 2 := by
    have hmul : D * k = D * (D * v ^ 2) := by
      calc D * k = (D * v) * (D * v) := hu
        _ = D * (D * v ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hD0) hmul
  exact ⟨v ^ 2, hk⟩

/-- On `E_D : Y^2 = X^3 + D^2 X` with `D` squarefree, writing `X / D = m / n` (`m, n > 0`)
forces `D ∣ m * n * (m^2 + n^2)` and hence `D ≤ 2 * (max m n)^4`. -/
theorem height_lower_bound {D m n : ℕ} (hD : Squarefree D)
    (hm : 0 < m) (hn : 0 < n) (hsq : IsSquare (D * (m * n * (m ^ 2 + n ^ 2)))) :
    D ∣ m * n * (m ^ 2 + n ^ 2) ∧ D ≤ 2 * (max m n) ^ 4 := by
  have hdvd : D ∣ m * n * (m ^ 2 + n ^ 2) := squarefree_dvd_of_isSquare_mul hD hsq
  refine ⟨hdvd, ?_⟩
  have hpos : 0 < m * n * (m ^ 2 + n ^ 2) := by positivity
  have hle : D ≤ m * n * (m ^ 2 + n ^ 2) := Nat.le_of_dvd hpos hdvd
  set M := max m n
  have hmM : m ≤ M := le_max_left m n
  have hnM : n ≤ M := le_max_right m n
  have hbound : m * n * (m ^ 2 + n ^ 2) ≤ 2 * M ^ 4 := by
    calc m * n * (m ^ 2 + n ^ 2)
        ≤ M * M * (M ^ 2 + M ^ 2) := by gcongr
      _ = 2 * M ^ 4 := by ring
  exact hle.trans hbound

/-- Explicit 2-isogeny from `E_{2d} : y^2 = x^3 + (2d)^2 x` to the congruent number
curve `E'_d : Y^2 = X^3 - d^2 X` over any field of characteristic `≠ 2`. -/
theorem two_isogeny_to_congruent_number {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {d x y : K} (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 3 + (2 * d) ^ 2 * x) :
    let X' := (x ^ 2 + (2 * d) ^ 2) / (4 * x)
    let Y' := y * (x ^ 2 - (2 * d) ^ 2) / (8 * x ^ 2)
    Y' ^ 2 = X' ^ 3 - d ^ 2 * X' := by
  intro X' Y'
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2 h4
  dsimp [X', Y']
  field_simp [hx, h4, h8]
  linear_combination 64 * (x ^ 2 - 4 * d ^ 2) ^ 2 * hcurve

#print axioms squarefree_dvd_of_isSquare_mul
#print axioms height_lower_bound
#print axioms two_isogeny_to_congruent_number

end HeightLowerBoundED
