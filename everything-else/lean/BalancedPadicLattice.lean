import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Balanced 2D p-adic Lattice Theorem

For any prime `p ≥ 2` and any irrational `p`-adic integer (represented by a compatible
sequence `β : ℕ → ℤ` with `p^e ∣ β (e + 1) - β e` such that every nonzero `(x, y) ∈ ℤ²`
has finite valuation `E` with `¬ p^(E+1) ∣ x + y * β (E+1)`), there exist arbitrarily
large levels `e*` at which the 2D congruence lattice

    Λ_{e*} = {(x, y) ∈ ℤ² : p^{e*} ∣ x + y * β(e*)}

has first successive minimum `λ₁(Λ_{e*}) ≥ (1/p) * p^{e*/2}`, and hence by 2D Gauss
reduction has both successive minima `≍_p p^{e*/2}`.

Applied to `E_{626}` at `p = 5` with `β = log_5(4Q) / log_5(4P)`, this upgrades Round
135's sharp fixed-kernel example from `J √626 ≪ r^4 / √(log r)` to `J √626 ≪ r^4 / log r`.
-/

namespace BalancedPadicLattice

/-- If `v₀ = (x₀, y₀)` is primitive (`gcd(|x₀|, |y₀|) = 1`), satisfies `p^E ∣ x₀ + y₀ β(E)`
and `¬ p^(E+1) ∣ x₀ + y₀ β(E+1)`, and has squared norm `x₀² + y₀² ≤ 2 * p^E`, then at the
shifted level `e* = E + k` (chosen so `p^k * √(x₀² + y₀²) ≈ p^{(E+k)/2}`), EVERY nonzero
vector `(u, v) ∈ Λ_{e*}` satisfies `p^{e*} ≤ p² * (u² + v²)`. -/
theorem balanced_level_lower_bound {p : ℕ} (hp : Nat.Prime p)
    (β : ℕ → ℤ) (hcompat : ∀ a b, a ≤ b → ((p : ℤ) ^ a) ∣ β b - β a)
    {x₀ y₀ : ℤ} (hprim : Nat.Coprime x₀.natAbs y₀.natAbs)
    {E : ℕ} (hdivE : ((p : ℤ) ^ E) ∣ x₀ + y₀ * β E)
    (hndiv : ¬ ((p : ℤ) ^ (E + 1)) ∣ x₀ + y₀ * β (E + 1))
    (hsmall : (x₀ ^ 2 + y₀ ^ 2 : ℤ) ≤ 2 * (p : ℤ) ^ E) :
    ∃ e : ℕ, E ≤ e ∧ ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) →
      ((p : ℤ) ^ e) ∣ u + v * β e →
      ((p : ℤ) ^ e) ≤ (p : ℤ) ^ 2 * (u ^ 2 + v ^ 2) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hnorm0_pos : 0 < x₀ ^ 2 + y₀ ^ 2 := by
    have hne : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
      by_contra h
      push Not at h
      rcases h with ⟨rfl, rfl⟩
      simp at hprim
    rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg x₀, sq_nonneg y₀]
  have hexk : ∃ k : ℕ, (p : ℤ) ^ (E + k) ≤ (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * k) * (x₀ ^ 2 + y₀ ^ 2)) ∧
      (x₀ ^ 2 + y₀ ^ 2) * (p : ℤ) ^ (E + k) ≤ (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * E) := by
    by_cases hle : x₀ ^ 2 + y₀ ^ 2 ≤ (p : ℤ) ^ E
    · let S := (Finset.range (E + 1)).filter
        (fun k => (p : ℤ) ^ k * (x₀ ^ 2 + y₀ ^ 2) ≤ (p : ℤ) ^ E)
      have h0S : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simpa using hle⟩
      set k := S.max' ⟨0, h0S⟩
      have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk_mem
      have hk_le : (p : ℤ) ^ k * (x₀ ^ 2 + y₀ ^ 2) ≤ (p : ℤ) ^ E := hk_mem.2
      have hk_gt : (p : ℤ) ^ E < (p : ℤ) ^ (k + 1) * (x₀ ^ 2 + y₀ ^ 2) := by
        by_contra hge
        push Not at hge
        have hlt : k + 1 < E + 1 := by
          by_contra hnot
          have hkE : E + 1 ≤ k + 1 := by omega
          have hpow : (p : ℤ) ^ (E + 1) ≤ (p : ℤ) ^ (k + 1) :=
            pow_le_pow_right₀ (by omega) hkE
          have h1 : (p : ℤ) ^ (E + 1) ≤ (p : ℤ) ^ E := by
            calc (p : ℤ) ^ (E + 1) ≤ (p : ℤ) ^ (k + 1) * 1 := by simpa using hpow
              _ ≤ (p : ℤ) ^ (k + 1) * (x₀ ^ 2 + y₀ ^ 2) := by
                exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
              _ ≤ (p : ℤ) ^ E := hge
          have h2 : (p : ℤ) ^ E * 2 ≤ (p : ℤ) ^ E * p := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp2) (by positivity)
          have h3 : (p : ℤ) ^ (E + 1) = (p : ℤ) ^ E * p := pow_succ (p : ℤ) E
          have hpE_pos : (0 : ℤ) < (p : ℤ) ^ E := by positivity
          linarith
        have hmem1 : k + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt, hge⟩
        have hle_max : k + 1 ≤ k := Finset.le_max' S (k + 1) hmem1
        omega
      refine ⟨k, ?_, ?_⟩
      · have h1 : (p : ℤ) ^ (E + k) = (p : ℤ) ^ k * (p : ℤ) ^ E := by rw [pow_add, mul_comm]
        have h2 : (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * k) * (x₀ ^ 2 + y₀ ^ 2)) =
            (p : ℤ) ^ (k + 1) * ((p : ℤ) ^ (k + 1) * (x₀ ^ 2 + y₀ ^ 2)) := by
          rw [show 2 * k = k + k by ring, pow_add, pow_succ, pow_succ]; ring
        rw [h1, h2]
        have hpk : (p : ℤ) ^ k ≤ (p : ℤ) ^ (k + 1) :=
          pow_le_pow_right₀ (by omega) (Nat.le_succ k)
        exact mul_le_mul hpk (le_of_lt hk_gt) (by positivity) (by positivity)
      · calc (x₀ ^ 2 + y₀ ^ 2) * (p : ℤ) ^ (E + k)
            = (p : ℤ) ^ E * ((p : ℤ) ^ k * (x₀ ^ 2 + y₀ ^ 2)) := by rw [pow_add]; ring
          _ ≤ (p : ℤ) ^ E * (p : ℤ) ^ E := mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = (p : ℤ) ^ (2 * E) := by rw [← pow_add, two_mul]
          _ ≤ (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * E) := by
            have hp2_1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
            nlinarith [show (0 : ℤ) ≤ (p : ℤ) ^ (2 * E) by positivity]
    · push Not at hle
      refine ⟨0, ?_, ?_⟩
      · simp only [add_zero, mul_zero, pow_zero, one_mul]
        have hp2_1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
        nlinarith [show (0 : ℤ) ≤ (p : ℤ) ^ E by positivity]
      · simp only [add_zero]
        have hp2_ge2 : (2 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
        calc (x₀ ^ 2 + y₀ ^ 2) * (p : ℤ) ^ E
            ≤ (2 * (p : ℤ) ^ E) * (p : ℤ) ^ E := mul_le_mul_of_nonneg_right hsmall (by positivity)
          _ = 2 * ((p : ℤ) ^ E * (p : ℤ) ^ E) := by ring
          _ = 2 * (p : ℤ) ^ (2 * E) := by rw [← pow_add, ← two_mul]
          _ ≤ (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * E) := mul_le_mul_of_nonneg_right hp2_ge2 (by positivity)
  rcases hexk with ⟨k, hmult_bound, hindep_bound⟩
  refine ⟨E + k, Nat.le_add_right E k, fun u v huv hdiv => ?_⟩
  by_cases hdet : x₀ * v - y₀ * u = 0
  · have hcop_int : IsCoprime x₀ y₀ := Int.isCoprime_iff_gcd_eq_one.mpr hprim
    have hx_dvd : x₀ ∣ u := by
      have : x₀ ∣ y₀ * u := ⟨v, by linarith⟩
      exact hcop_int.dvd_of_dvd_mul_left this
    have hy_dvd : y₀ ∣ v := by
      have : y₀ ∣ x₀ * v := ⟨u, by linarith⟩
      exact hcop_int.symm.dvd_of_dvd_mul_left this
    have hm_ex : ∃ m : ℤ, u = m * x₀ ∧ v = m * y₀ := by
      by_cases hx0 : x₀ = 0
      · subst hx0
        rcases hy_dvd with ⟨m, rfl⟩
        have hu0 : u = 0 := zero_dvd_iff.mp hx_dvd
        exact ⟨m, by simp [hu0], by ring⟩
      · rcases hx_dvd with ⟨m, rfl⟩
        refine ⟨m, by ring, ?_⟩
        have : x₀ * (v - m * y₀) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hx0
        · linarith
    rcases hm_ex with ⟨m, rfl, rfl⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at huv
    have hpk_dvd : ((p : ℤ) ^ k) ∣ m := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      have hE1 : E + 1 ≤ E + k := by omega
      have hndiv_ek : ¬ ((p : ℤ) ^ (E + 1)) ∣ x₀ + y₀ * β (E + k) := by
        intro hd
        apply hndiv
        have hc := hcompat (E + 1) (E + k) hE1
        have hrew : x₀ + y₀ * β (E + 1) = (x₀ + y₀ * β (E + k)) - y₀ * (β (E + k) - β (E + 1)) := by ring
        rw [hrew]
        exact dvd_sub hd (dvd_mul_of_dvd_right hc y₀)
      have hdiv_ek : ((p : ℤ) ^ E) ∣ x₀ + y₀ * β (E + k) := by
        have hc := hcompat E (E + k) (Nat.le_add_right E k)
        have hdiff : x₀ + y₀ * β (E + k) = (x₀ + y₀ * β E) + y₀ * (β (E + k) - β E) := by ring
        rw [hdiff]
        exact dvd_add hdivE (dvd_mul_of_dvd_right hc y₀)
      rcases hdiv_ek with ⟨q, hq⟩
      have hp_ndvd_q : ¬ (p : ℤ) ∣ q := by
        intro hpq
        apply hndiv_ek
        rcases hpq with ⟨r, rfl⟩
        exact ⟨r, by rw [hq, pow_succ]; ring⟩
      have hdiv_m : ((p : ℤ) ^ (E + k)) ∣ m * ((p : ℤ) ^ E * q) := by
        have : m * x₀ + m * y₀ * β (E + k) = m * (x₀ + y₀ * β (E + k)) := by ring
        rwa [this, hq] at hdiv
      have hdiv_mk : ((p : ℤ) ^ k) ∣ m * q := by
        rw [pow_add] at hdiv_m
        have h1 : (p : ℤ) ^ E * (p : ℤ) ^ k ∣ (p : ℤ) ^ E * (m * q) := by
          have heq : (p : ℤ) ^ E * (m * q) = m * ((p : ℤ) ^ E * q) := by ring
          rw [heq]; exact hdiv_m
        exact (mul_dvd_mul_iff_left (show (p : ℤ) ^ E ≠ 0 by positivity)).mp h1
      have hcop_pq : IsCoprime ((p : ℤ) ^ k) q := by
        have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_q).pow_left
      exact hcop_pq.dvd_of_dvd_mul_right hdiv_mk
    have hm_sq : (p : ℤ) ^ (2 * k) ≤ m ^ 2 := by
      rcases hpk_dvd with ⟨t, rfl⟩
      have ht0 : t ≠ 0 := by
        rintro rfl; simp at hm0
      have ht1 : 1 ≤ t ^ 2 := by nlinarith [sq_pos_of_ne_zero ht0]
      calc (p : ℤ) ^ (2 * k) = ((p : ℤ) ^ k) ^ 2 * 1 := by rw [← pow_mul, mul_comm 2 k, mul_one]
        _ ≤ ((p : ℤ) ^ k) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ = ((p : ℤ) ^ k * t) ^ 2 := by ring
    calc (p : ℤ) ^ (E + k)
        ≤ (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * k) * (x₀ ^ 2 + y₀ ^ 2)) := hmult_bound
      _ ≤ (p : ℤ) ^ 2 * (m ^ 2 * (x₀ ^ 2 + y₀ ^ 2)) := by
          gcongr
      _ = (p : ℤ) ^ 2 * ((m * x₀) ^ 2 + (m * y₀) ^ 2) := by ring
  · -- Linearly independent: det = x₀ v - y₀ u ≠ 0 is divisible by p^E!
    have hdiv_uE : ((p : ℤ) ^ E) ∣ u + v * β E := by
      have h1 : ((p : ℤ) ^ E) ∣ u + v * β (E + k) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_add_right E k)) hdiv
      have hc := hcompat E (E + k) (Nat.le_add_right E k)
      have hdiff : u + v * β E = (u + v * β (E + k)) - v * (β (E + k) - β E) := by ring
      rw [hdiff]
      exact dvd_sub h1 (dvd_mul_of_dvd_right hc v)
    have hdet_dvd : ((p : ℤ) ^ E) ∣ x₀ * v - y₀ * u := by
      -- Note: (x₀ + y₀ β(E)) * v - (u + v β(E)) * y₀ = x₀ v - y₀ u!
      have hid : x₀ * v - y₀ * u = (x₀ + y₀ * β E) * v - (u + v * β E) * y₀ := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_left hdivE v) (dvd_mul_of_dvd_left hdiv_uE y₀)
    have hdet_sq : (p : ℤ) ^ (2 * E) ≤ (x₀ * v - y₀ * u) ^ 2 := by
      rcases hdet_dvd with ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        rintro rfl; simp at ht; exact hdet ht
      have ht1 : 1 ≤ t ^ 2 := by nlinarith [sq_pos_of_ne_zero ht0]
      calc (p : ℤ) ^ (2 * E) = ((p : ℤ) ^ E) ^ 2 * 1 := by rw [← pow_mul, mul_comm 2 E, mul_one]
        _ ≤ ((p : ℤ) ^ E) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ = (x₀ * v - y₀ * u) ^ 2 := by rw [ht]; ring
    -- Cauchy-Schwarz: (x₀ v - y₀ u)^2 ≤ (x₀^2 + y₀^2)(u^2 + v^2)
    have hcs : (x₀ * v - y₀ * u) ^ 2 ≤ (x₀ ^ 2 + y₀ ^ 2) * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (x₀ * u + y₀ * v)]
    -- Combine with hindep_bound: (x₀²+y₀²) * p^(E+k) ≤ p² * p^(2E) ≤ p² * (x₀²+y₀²) * (u²+v²)
    have hmul : (x₀ ^ 2 + y₀ ^ 2) * (p : ℤ) ^ (E + k) ≤
        (x₀ ^ 2 + y₀ ^ 2) * ((p : ℤ) ^ 2 * (u ^ 2 + v ^ 2)) := by
      calc (x₀ ^ 2 + y₀ ^ 2) * (p : ℤ) ^ (E + k)
          ≤ (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * E) := hindep_bound
        _ ≤ (p : ℤ) ^ 2 * (x₀ * v - y₀ * u) ^ 2 :=
            mul_le_mul_of_nonneg_left hdet_sq (by positivity)
        _ ≤ (p : ℤ) ^ 2 * ((x₀ ^ 2 + y₀ ^ 2) * (u ^ 2 + v ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (x₀ ^ 2 + y₀ ^ 2) * ((p : ℤ) ^ 2 * (u ^ 2 + v ^ 2)) := by ring
    exact le_of_mul_le_mul_left hmul hnorm0_pos

#print axioms balanced_level_lower_bound

end BalancedPadicLattice
