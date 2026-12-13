module

/- Adapted from OpenAI, openai/math, 0a7d702, Apache-2.0.
   The final degree comparison in ABC/Rational/{Split,Splitting}.lean
   retains a linear factor. The original residual factors, jet inverse,
   and coefficient pairing are reused without change. -/

public import OAI.NumberTheory.ABC.Rational.Splitting
import all OAI.NumberTheory.ABC.Rational.Split

noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport

open OAI.NumberTheory.ABC.Witt MvPolynomial Split Rational

public theorem linear_split :
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar (((s : ℝ) + 3) * D) (ρ * D) := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res _ _ hρ hf J D
  obtain ⟨Φ, hΦ, hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply, Form.S_apply]
    by_cases h : t = ℓ
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i ℓ
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · change ((s:ℝ) + 2) * D + ρ * D ≤ _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hρ])
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)

end OAI.NumberTheory.ABC.DigitTransport

#print axioms OAI.NumberTheory.ABC.DigitTransport.linear_split
