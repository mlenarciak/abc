import ABCHeight.Interpolation.PrimeChains
import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Clearing the common Frobenius power

The selected mark at position j is v(x_j) raised to p^(2r).
The independently parametrized polynomial at a high slot uses instead
the p^r power of v(x_j). Substitution into X_i^(p^r) gives the desired
marked polynomial with z replaced by z^(p^r).
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]

def twist (p r : ℕ) (u : ℕ → K) (j : ℕ) := u j ^ p^r

lemma power_identity {a b : ℕ} (p : ℕ) (x : K) :
    (x ^ p^a) ^ p^b = x ^ p^(a+b) := by rw [← pow_mul, pow_add]

lemma powSums_twist {q r b i j : ℕ} (u : ℕ → K) (hb : b ≤ r)
    (hj : j+1 = p^b * (i+1)) :
    (powSums q (twist p r u) j) ^ p^(r-b) =
      expand (p^r) (powSums q (twist p (r+(r-b)) u) i) := by
  unfold powSums
  rw [sum_pow_char_pow, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_pow, ← map_pow, twist, power_identity, map_mul, expand_C,
    map_pow (expand _), expand_X, ← pow_mul, ← pow_mul]
  have he : (j+1) * p^(r-b) = p^r * (i+1) := by
    rw [hj, mul_right_comm, ← pow_add, Nat.add_sub_of_le hb]
  rw [he]
  rfl

lemma powSums_linear {q i : ℕ} {u : Fin d → ℕ → K} {v : ℕ → K} {a : Fin d → K}
    (h : ∀ j, ∑ l, a l * u l j = v j) :
    ∑ l, C (a l) * powSums q (u l) i = powSums q v i := by
  unfold powSums
  simp only [mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  simp only [← sum_mul, ← map_sum, h]

lemma power_injective {H : ℕ → MP K}
    (h : ∀ P : MP K, P ≠ 0 → aeval H P ≠ 0) {N : ℕ} (hN : 0 < N)
    (a b : ℕ → ℕ) (ha : ∀ i, b i * a i = N) :
    ∀ P : MP K, P ≠ 0 → aeval (fun i => (H i) ^ a i) P ≠ 0 := by
  let A (i : ℕ) := (X i : MP K) ^ a i
  let B (i : ℕ) := (X i : MP K) ^ b i
  have he : (aeval B).comp (aeval A) = expand N := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, expand_X]
    unfold A
    rw [map_pow, aeval_X]
    unfold B
    rw [← pow_mul, ha]
  intro P hn
  have hA : aeval A P ≠ 0 := by
    intro hz
    exact expand_ne_zero hN |>.mpr hn <| by rw [← he, AlgHom.comp_apply, hz, map_zero]
  have hh := h _ hA
  rw [compose_eval] at hh
  simpa only [A, map_pow, aeval_X] using hh

lemma height_power {r : ℕ} {v : Fin d → K} {x : ℕ → Fin d} {i : ℕ}
    (hi : i ∈ Ico (r/p^d) r) :
    (rowPowers (Ico (r/p^d) r) (core p) (tags p r v) x i)^p^(min r (height p i)) =
      powSums (r-r/p^d) (twist p r (v ∘ x)) i := by
  have hbi := (height_le p i).trans (mem_Ico.mp hi).2.le
  rw [rowPowers, ite_eq_left hi, Nat.card_Ico, min_eq_right hbi, sum_pow_char_pow, powSums]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_pow, ← map_pow, tags, power_identity, Nat.sub_add_cancel hbi,
    ← pow_mul, mul_comm (core p i), core_height]
  rfl

theorem independent_high [Infinite K] {v : Fin d → K} (hv : IndependentMarks p v) (hd : 1 ≤ d)
    (r : ℕ) :
    ∃ (x : ℕ → Fin d) (W : ℕ → MP K),
      (∀ P : MP K, P ≠ 0 → aeval W P ≠ 0) ∧
      ∀ i ∈ Ico (r/p^d) r, W i = powSums (r-r/p^d) (twist p r (v ∘ x)) i := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨x,hx⟩ := row_injective (high_rows hv r)
  let a (i : ℕ) := p^(min r (height p i))
  refine ⟨x, fun i => (rowPowers _ _ _ x i)^a i,?_,fun _ hi => height_power hi⟩
  exact power_injective hx (pow_pos (Fact.out : p.Prime).pos r) a
    (fun i => p^(r-min r (height p i)))
    (fun i => by rw [show a i = _ from rfl, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)])

end ABCHeight.Interpolation
