module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The probe degree U and energy degree T need only satisfy J ≤ U.
   The final cost can be any κ ≥ s+3. -/

public import OAI.NumberTheory.ABC.Rational.Split
import all OAI.NumberTheory.ABC.Rational.Split

noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt MvPolynomial Split

@[expose] public def ShiftedResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (U T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * U - ∑ e, (quota ε U e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε U e) * R)

variable {σ : Type} {p s : ℕ} [Fact p.Prime] [NeZero s]

variable {ι : Type} {E T U : ℕ} {F : Form σ E} {ε ρ : ℝ}
  {z : ι → σ → ℤ} {iStar : ι}

/-- The low degree factors after separation. -/
private theorem shiftedFactors [Fintype σ]
    (res : ShiftedResidual p s F ε ρ U T z iStar)
    (hJU : ⌊ρ * (T:ℝ)⌋₊ ≤ U) (hρ : ρ ≤ 1) (hf : Fintype.card σ ≤ T) :
    let J := ⌊ρ * T⌋₊
    let D := T * P p s
    let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
    ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B : Mixed σ s (ZMod p),
        WittDeg p ((s + 2) * D) B ∧
        B.totalDegree + J ≤ F.L ε U J ℓ ∧
        ∀ i, Rect (zw i) (ρ * D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε U J ℓ)) * B))
          (C Φ) := by
  intro J D zw
  have hp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * (2 * J) ≤
      (s + 2) * D := by
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ, hΦ, hall⟩ := res
  refine ⟨Φ, hΦ, fun ℓ => ?_⟩
  obtain ⟨R, hM, hE, hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e : Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B, hW, ht, hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B, hW, Nat.add_le_add ht hJU, fun i => ?_⟩
  conv => enter [4, 2, 1, 2]; simp only [Form.h, map_prod, map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm

public theorem shiftedSplit :
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {U T : ℕ} {κ : ℝ} {z : ι → σ → ℤ} {iStar : ι},
    ShiftedResidual p s F ε ρ U T z iStar →
    ⌊ρ * (T:ℝ)⌋₊ ≤ U → (s:ℝ)+3 ≤ κ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε U J (z i) ℓ).map Int.cast)
      0 iStar (κ * D) (ρ * D)

 := by
  intro p s hp hne σ ι hσ hdec E F ε ρ U T κ z iStar res hJU hκ hρ hf J D
  obtain ⟨Φ, hΦ, hall⟩ := shiftedFactors res hJU hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε U J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply, Form.S_apply]
    by_cases h : t = ℓ
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (F.h ε U J ℓ) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i ℓ
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · change ((s:ℝ)+2)*D + ρ*D ≤ _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hκ, hρ])
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)

end OAI.NumberTheory.ABC.Rational
