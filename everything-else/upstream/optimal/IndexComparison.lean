import IntegerPowers
import OAI.NumberTheory.ABC.Effective.Statement

/-!
Comparison in exactly the same tower as OpenAI's Lean log-radical statement.
These are sharp integer comparison factors for the two specified formulas.
No optimality of the height threshold itself is asserted.
-/
namespace ABCHeight.Direct

open OAI.NumberTheory.ABC.Effective TwoNorms.Benchmark

noncomputable section

def smallest (ε : ℝ) : ℕ :=
  max 38 ⌈(1440000 + 1235716*ε) / (346573*ε)⌉₊

def oldIndex (η : ℝ) : ℕ := ⌈64000 / η⌉₊

theorem same_tower (η : ℝ) : heightThreshold η = tower (oldIndex η) := by
  rfl

theorem least {ε : ℝ} (he : 0 < ε) (j : ℕ) :
    smallest ε ≤ j ↔ Adequate ε j := by
  rw [smallest, max_le_iff, Nat.ceil_le, div_le_iff₀ (by positivity)]
  unfold Adequate
  ring_nf

theorem minimal {ε : ℝ} (he : 0 < ε) :
    Adequate ε (smallest ε) := (least he _).mp le_rfl

theorem rational_index {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    smallest ((p:ℝ)/q) = index p q := by
  have he : 0 < (p:ℝ) / q := by positivity
  apply le_antisymm ((least he _).mpr (index_ok hp hq))
  have h := minimal he
  refine max_le h.1 ?_
  have h₁ := h.2
  field_simp at h₁
  have h₂ : (1440000:ℝ)*q + 1235716*p ≤ smallest ((p:ℝ)/q) * (346573*p) := by
    linarith only [h₁]
  have h₃ : 1440000*q + 1235716*p ≤ smallest ((p:ℝ)/q) * (346573*p) := by
    exact_mod_cast h₂
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 346573*p)).mpr
  omega

theorem beyond_floor {ε η : ℝ} (he : 0 < ε) (hy : 0 < η)
    (link : (1-η)*(1+ε) ≥ 1) (hj : 38 < smallest ε) :
    15241 * smallest ε < oldIndex η := by
  let j := smallest ε
  have hj' : 39 ≤ (j:ℝ) := by exact_mod_cast (show 39 ≤ j from hj)
  have hc : ¬ Adequate ε (j-1) := by
    rw [← least he]
    change ¬ j ≤ j-1
    omega
  have hb : (1440000:ℝ) + 1235716*ε > 346573*(j-1:ℕ)*ε :=
    lt_of_not_ge (fun h => hc ⟨by omega,h⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hb
  have link' : η ≤ ε - η*ε := by linarith
  have t : ((346573:ℝ)*j-142289)*η < 1440000 := by
    apply lt_of_mul_lt_mul_right _ he.le
    linarith only [mul_lt_mul_of_pos_left hb hy, link']
  have h : (15241:ℝ)*j < 64000/η := by
    rw [lt_div_iff₀ hy]
    linarith only [t,mul_le_mul_of_nonneg_right hj' hy.le,hy]
  have h' := lt_of_lt_of_le h (Nat.le_ceil _)
  exact_mod_cast h'

theorem all_indices {ε η : ℝ} (he : 0 < ε) (hy : 0 < η) (hhalf : η < 1/2)
    (link : (1-η)*(1+ε) ≥ 1) :
    3368 * smallest ε < oldIndex η := by
  by_cases hj : 38 < smallest ε
  · have := beyond_floor he hy link hj
    omega
  · have h : (128000:ℝ) < 64000/η := (lt_div_iff₀ hy).mpr (by linarith)
    have h' := lt_of_lt_of_le h (Nat.le_ceil _)
    have hh : 128000 < oldIndex η := by unfold oldIndex; exact_mod_cast h'
    omega

/-- Both integer factors are best possible for these index definitions. -/
theorem sharp_indices :
    (∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ η < 1/2 ∧ (1-η)*(1+ε) ≥ 1 ∧
      smallest ε = 38 ∧ oldIndex η = 128001 ∧ oldIndex η ≤ 3369 * smallest ε) ∧
    (∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ η < 1/2 ∧ (1-η)*(1+ε) ≥ 1 ∧
      smallest ε = 39 ∧ oldIndex η = 594403 ∧ oldIndex η ≤ 15242 * smallest ε) := by
  constructor
  · have hs : smallest 1 = 38 := by
      have hh := rational_index (p:=1) (q:=1) (by decide) (by decide)
      norm_num [index] at hh
      exact hh
    have ho : oldIndex (64000/128001) = 128001 := by norm_num [oldIndex]
    refine ⟨1,64000/128001, by norm_num, by norm_num, by norm_num, by norm_num,hs,ho,?_⟩
    rw [ho,hs]
    decide
  · have hs : smallest (64000/530403) = 39 := by
      have hh := rational_index (p:=64000) (q:=530403) (by decide) (by decide)
      norm_num [index] at hh
      exact hh
    have ho : oldIndex (64000/594403) = 594403 := by norm_num [oldIndex]
    refine ⟨64000/530403,64000/594403, by norm_num, by norm_num, by norm_num,
      by norm_num,hs,ho,?_⟩
    rw [ho,hs]
    decide

/-- A direct logarithmic estimate together with the comparison to
any saving fraction that suffices by the original log-radical theorem. -/
theorem improved_log {ε η : ℝ} (he : 0 < ε) (hy : 0 < η) (hhalf : η < 1/2)
    (link : (1-η)*(1+ε) ≥ 1) :
    ∃ j : ℕ, Adequate ε j ∧ 3368 * j < oldIndex η ∧
      (38 < j → 15241 * j < oldIndex η) ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → a.Coprime b →
        (tower j:ℝ) ≤ Real.log c →
        Real.log c < (1+ε) * Real.log (OAI.NumberTheory.ABC.radical (a*b*c)) := by
  refine ⟨smallest ε, minimal he, all_indices he hy hhalf link, beyond_floor he hy link, ?_⟩
  intro a b c ha hb hab hc h
  exact shifted he (minimal he) ha hb hab hc h

#print axioms sharp_indices
#print axioms improved_log

#print axioms same_tower
#print axioms least
#print axioms rational_index
#print axioms beyond_floor
#print axioms all_indices

end
end ABCHeight.Direct
