import WideCapBasis

/-! A smaller window containing every optimal multiplier, including ties. -/
namespace ABCHeight.WideCap

open Real TwoNorms.Benchmark OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

variable {δ : ℝ} {t : RawTriple}

/-- The radius d is the reciprocal of the defect giving exponent 1+δ. -/
noncomputable def radius (δ : ℝ) : ℝ := (1+δ)/δ

noncomputable def powerIndex (δ : ℝ) : ℕ := clock (radius δ + 0.000001)

noncomputable def limit (δ : ℝ) : ℕ := 3 ^ tower (powerIndex δ)

def window (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < limit δ}

theorem radius_one (hδ : 0 < δ) : 1 < radius δ := by
  rw [radius,lt_div_iff₀ hδ]
  linarith

lemma discount_eq (hδ : 0 < δ) :
    1 / discount δ = radius δ + 0.000001 := by
  unfold discount radius
  field_simp
  ring

lemma enough (hδ : 0 < δ) :
    log 2 < (tower (powerIndex δ) : ℝ) * discount δ / 1000000 := by
  have he : 0 < discount δ := by unfold discount; positivity
  have hu : 1 ≤ 1 / discount δ := by
    rw [discount_eq hδ]
    linarith only [radius_one hδ]
  have hi : 1 / discount δ ≤ powerIndex δ := by
    have hh : score (1 / discount δ) ≤ powerIndex δ := by
      rw [discount_eq hδ]
      exact (clock_spec.mp (le_refl _)).2
    unfold score at hh
    linarith only [hh,hu,Real.log_nonneg hu]
  have hs : (1000000:ℝ) * (powerIndex δ + 1) ≤ tower (powerIndex δ) := by
    exact_mod_cast tower_scale (show 1 ≤ powerIndex δ from
      le_trans (by decide : 1 ≤ 16) clock_pos)
  linarith only [(div_le_iff₀ he).mp hi,he,log_two_lt_d9,mul_le_mul_of_nonneg_right hs he.le]

lemma limit_seed (δ : ℝ) : 2 < limit δ :=
  Nat.le_pow (show 0 < tower (powerIndex δ) from pow_pos (by decide) _)

lemma height_of_limit {c : ℕ} (ht : limit δ ≤ c) :
    (tower (powerIndex δ):ℝ) ≤ log c := by
  have h3 : (1:ℝ) ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  have hN : 0 < (limit δ:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (limit_seed δ))
  refine le_trans ?_ (log_le_log hN (Nat.cast_le.mpr ht))
  rw [limit,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h3

private lemma rad_pos (n : ℕ) : 0 < (radical n:ℝ) :=
  Nat.cast_pos.mpr (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)

private lemma ratio_pos (δ : ℝ) (ht : Admissible t) : 0 < ratio δ t :=
  div_pos (Nat.cast_pos.mpr (ht.2.2.1 ▸ add_pos ht.1 ht.2.1)) (rpow_pos_of_pos (rad_pos _) _)

private lemma log_ratio (δ : ℝ) (ht : Admissible t) :
    log (ratio δ t) = log t.2.2 - (1+δ)*log (radical (t.1*t.2.1*t.2.2)) := by
  have hc : 0 < (t.2.2:ℝ) := Nat.cast_pos.mpr (ht.2.2.1 ▸ add_pos ht.1 ht.2.1)
  rw [ratio,log_div hc.ne' (rpow_pos_of_pos (rad_pos _) _).ne',log_rpow (rad_pos _)]

private lemma ratio_seed (δ : ℝ) : ratio δ (1,1,2) = (2:ℝ)^(-δ) := by
  simp only [ratio,one_mul,radical,Nat.prime_two.primeFactors,
    Finset.prod_singleton,id_eq,Nat.cast_ofNat]
  simpa using (rpow_sub (show (0:ℝ)<2 by norm_num) 1 (1+δ)).symm

theorem ratio_strict (hδ : 0 < δ) (ht : Admissible t) (h : limit δ ≤ t.2.2) :
    ratio δ t < ratio δ (1,1,2) := by
  have he : 0 < discount δ := by unfold discount; positivity
  have hh := height_of_limit h
  have hc : Joint.expandedIndex (discount δ) = powerIndex δ := by
    unfold Joint.expandedIndex
    rw [discount_eq hδ]
    rfl
  have hR := Joint.every_expanded_defect _ he ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (by rwa [hc])
  apply (log_lt_log_iff (ratio_pos _ ht) (ratio_pos _ (by decide : Admissible (1,1,2)))).mp
  rw [log_ratio _ ht,ratio_seed,log_rpow (by norm_num)]
  calc
    _ < log t.2.2 - (1 + δ) * ((1 - discount δ) * log t.2.2) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_left hR (by positivity)) _
    _ = -δ * (log t.2.2 * discount δ / 1000000) := power_defect hδ _
    _ < -δ * log 2 := mul_lt_mul_of_neg_left ((enough hδ).trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh he.le) (by norm_num)))
      (neg_neg_of_pos hδ)

theorem comparison (hδ : 0 < δ) :
    8000 * powerIndex δ < oldIndex (eta δ) ∧
    (16 < powerIndex δ → 40807 * powerIndex δ < oldIndex (eta δ)) := by
  have hd := radius_one hδ
  have eq : oldIndex (eta δ) = former (radius δ + 1) := by
    unfold oldIndex eta former radius
    congr 1
    field_simp
    ring
  rw [eq]
  constructor
  · exact global_comparison (by linarith only [hd] : 2 < radius δ + 1)
      (by linarith only [hd]) (by linarith)
  · intro hm
    exact (affine_comparison (d := radius δ) (by linarith only [hd]) le_rfl hm).2

lemma limit_le_cutoff (hδ : 0 < δ) : limit δ ≤ cutoff δ := by
  have hh : powerIndex δ ≤ oldIndex (eta δ) := by have := (comparison hδ).1; omega
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left hm 50)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left ht 3)
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hc

theorem global_upper (hδ : 0 < δ) (ht : Admissible t) : ratio δ t ≤ optimum δ := by
  have hh : ∀ u ∈ window δ, ratio δ u ≤ optimum δ := fun u hu =>
    (old_greatest δ).2 (Set.mem_image_of_mem _ (show u ∈ cut δ from
      ⟨hu.1,hu.2.trans_le (limit_le_cutoff hδ)⟩))
  by_cases h : t.2.2 < limit δ
  · exact hh _ ⟨ht,h⟩
  exact (ratio_strict hδ ht (le_of_not_gt h)).le.trans (hh _ ⟨by decide,limit_seed δ⟩)

theorem localize (hδ : 0 < δ) (ht : Admissible t) (h : ratio δ t = optimum δ) :
    t ∈ window δ := by
  refine ⟨ht,lt_of_not_ge ?_⟩
  intro hh
  exact (ratio_strict hδ ht hh).not_ge ((global_upper hδ (by decide : Admissible (1,1,2))).trans_eq
    h.symm)

theorem greatest (hδ : 0 < δ) : IsGreatest (ratio δ '' window δ) (optimum δ) := by
  obtain ⟨u,hu,he⟩ := (old_greatest δ).1
  refine ⟨⟨u,localize hδ hu.1 he,he⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact global_upper hδ hv.1

#print axioms ratio_strict
#print axioms localize
#print axioms greatest
#print axioms comparison

end ABCHeight.WideCap
