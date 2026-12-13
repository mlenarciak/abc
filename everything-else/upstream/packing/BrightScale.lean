import BrightWeight

/-! A rank bound for row-scaled monomials in the same scalar coordinates. -/
open Matrix
noncomputable section
namespace BrightABC.Compress

variable {I W J A : Type} [Fintype I] (w : Weight) (z : W → I → ℝ)

def basis (q : A → W → ℝ) (B : ℝ) : (A × admissible w I B) → W → ℝ :=
  fun p => q p.1 * ev z p.2.val

lemma scaled_mem {B : ℝ} (q : A → W → ℝ) (i : A) {x : W → ℝ}
    (hx : x ∈ space w z B) :
    q i * x ∈ Submodule.span ℝ (Set.range (basis w z q B)) := by
  refine Submodule.span_induction (p := fun x _ =>
    q i * x ∈ Submodule.span ℝ (Set.range (basis w z q B))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨ν, hν, rfl⟩
    exact Submodule.subset_span ⟨(i, ⟨ν, hν⟩), rfl⟩
  · simp
  · intro x y _ _ h g
    rw [mul_add]
    exact Submodule.add_mem _ h g
  · intro a x _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a h

variable [Fintype W] [Fintype A]

theorem scaled_rank {B : ℝ} (hB : 0 < B) (q : A → W → ℝ)
    (K : Matrix W W ℝ)
    (h : ∀ y, K.col y ∈ Submodule.span ℝ (Set.range (basis w z q B))) :
    K.rank * B ≤ Fintype.card A * w.Z ^ Fintype.card I := by
  classical
  let := (finite_mass w I hB).fintype
  let f := basis w z q B
  have ha : K.rank ≤ Fintype.card (A × admissible w I B) := by
    rw [Matrix.rank_eq_finrank_span_cols]
    calc
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range f)) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact h y))
      _ ≤ (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
      _ ≤ _ := by
        rw [Set.toFinset_range]
        exact (Finset.card_image_le).trans (by simp)
  have hc := mass_card w (admissible w I B).toFinset (B := B) (by simp)
  rw [Set.toFinset_card] at hc
  rw [Fintype.card_prod] at ha
  calc
    _ ≤ ((Fintype.card A * Fintype.card (admissible w I B) : ℕ) : ℝ) * B := by gcongr
    _ ≤ _ := by rw [Nat.cast_mul, mul_assoc]; gcongr

variable [Fintype J]

theorem compressed_rank (B : J → ℝ) (hB : ∀ j, 0 < B j)
    (q : J → A → W → ℝ) (K : Matrix W W ℝ)
    (f : J → W → W → ℝ)
    (hK : ∀ x y, K x y = ∏ j, f j y x)
    (h : ∀ j y, ∃ g : A → W → ℝ, (∀ a, g a ∈ space w z (B j)) ∧
        f j y = ∑ a, q j a * g a) :
    K.rank * (∏ j, B j) ≤ (Fintype.card A : ℝ) ^ Fintype.card J *
        w.Z ^ Fintype.card I := by
  classical
  let Q : (J → A) → W → ℝ := fun ν => ∏ j, q j (ν j)
  have he : (Fintype.card A : ℝ) ^ Fintype.card J = Fintype.card (J → A) := by
    simp
  rw [he]
  refine scaled_rank w z (Finset.prod_pos fun i _ => hB i) Q K ?_
  intro y
  choose g hg hf using fun j => h j y
  rw [show K.col y = ∏ j, f j y by
    ext x; simp [Matrix.col, hK, Finset.prod_apply]]
  simp_rw [hf]
  rw [Finset.prod_univ_sum (fun _ : J => Finset.univ) (fun j a => q j a * g j a)]
  refine Submodule.sum_mem _ fun ν _ => ?_
  rw [Finset.prod_mul_distrib]
  exact scaled_mem w z Q ν (space_prod w z Finset.univ (fun j => (hB j).le)
    (x := fun j => g j (ν j)) fun j => hg j _)

end BrightABC.Compress
