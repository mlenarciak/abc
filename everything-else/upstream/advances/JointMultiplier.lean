import JointUniform

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The cutoff trades a small part of the constant term in the real
   defect estimate for strict comparison with the same seed. -/

namespace ABCHeight.Joint

open Real TwoNorms.Benchmark OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

variable {δ : ℝ} {t : RawTriple}

noncomputable def powerIndex (δ : ℝ) : ℕ := index (δ / (1 + δ))

noncomputable def discount (δ : ℝ) : ℝ := δ / (1 + 1.000001 * δ)

noncomputable def limit (δ : ℝ) : ℕ := 3 ^ tower (powerIndex δ)

def window (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < limit δ}

lemma power_index {m : ℕ} (hδ : 0 < δ) :
    powerIndex δ ≤ m ↔ 38 ≤ m ∧ 3.988764 ≤ δ * (m - 3.762214) := by
  rw [powerIndex,index_le (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith only [h])

lemma discount_index (hδ : 0 < δ) :
    3.988764 ≤ discount δ * (powerIndex δ + 0.226554) := by
  have hh := ((power_index hδ).mp (le_refl (powerIndex δ))).2
  rw [discount,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hh,hδ]

lemma tower_scale {m : ℕ} (hm : 1 ≤ m) : 1000000 * (m+1) ≤ tower m := by
  have h : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hl := Nat.pow_le_pow_left h 49
  have hu : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have ha : 1000000*(m+1) ≤ (2^m)^50 := by
    rw [show (50:ℕ)=49+1 by decide,pow_succ]
    exact Nat.mul_le_mul (le_trans (by decide : 1000000 ≤ 2^49) hl) hu
  exact ((ha.trans Nat.lt_two_pow_self.le).trans (Nat.le_self_pow
    (by decide : (3:ℕ) ≠ 0) _)).trans Nat.lt_two_pow_self.le

lemma limit_seed (δ : ℝ) : 2 < limit δ :=
  Nat.le_pow (show 0 < tower (powerIndex δ) from pow_pos (by decide) _)

lemma enough (hδ : 0 < δ) :
    log 2 < (tower (powerIndex δ) : ℝ) * discount δ / 1000000 := by
  have hh := discount_index hδ
  have hh' : 0 < discount δ := by unfold discount;positivity
  have hm := index_floor (δ/(1+δ))
  have hs : (1000000:ℝ) * (powerIndex δ + 1) ≤ tower (powerIndex δ) := by
    exact_mod_cast tower_scale (show 1 ≤ powerIndex δ from le_trans (by decide) hm)
  linarith only [hh,hh',log_two_lt_d9,mul_le_mul_of_nonneg_right hs hh'.le]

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

lemma power_defect (hδ : 0 < δ) (H : ℝ) :
    H-(1+δ)*((1-discount δ)*H) = -δ * (H * discount δ / 1000000) := by
  unfold discount
  field_simp
  ring

theorem ratio_strict (hδ : 0 < δ) (ht : Admissible t) (h : limit δ ≤ t.2.2) :
    ratio δ t < ratio δ (1,1,2) := by
  have he : 0 < discount δ := by unfold discount;positivity
  have hh := height_of_limit h
  have hR := every_index_sharp (index_floor (δ/(1+δ))) he (discount_index hδ)
    ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 hh
  apply (log_lt_log_iff (ratio_pos _ ht) (ratio_pos _ (by decide : Admissible (1,1,2)))).mp
  rw [log_ratio _ ht,ratio_seed,log_rpow (by norm_num)]
  calc
    _ < log t.2.2 - (1 + δ) * ((1 - discount δ) * log t.2.2) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_left hR (by positivity)) _
    _ = -δ * (log t.2.2 * discount δ / 1000000) := power_defect hδ _
    _ < -δ * log 2 := mul_lt_mul_of_neg_left ((enough hδ).trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh he.le) (by norm_num)))
      (neg_neg_of_pos hδ)

lemma power_comparison (hδ : 0 < δ) :
    3368 * powerIndex δ < oldIndex (eta δ) := by
  have he : 0 < eta δ := by unfold eta;positivity
  have hhalf : eta δ < 1 / 2 := by
    rw [eta,div_lt_iff₀ (by positivity)]
    linarith
  have hf := ((index_le he).mp (le_refl (index (eta δ))))
  have hm : powerIndex δ ≤ index (eta δ) := by
    apply (power_index hδ).mpr
    refine ⟨hf.1,?_⟩
    have hh := hf.2
    rw [eta,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
    unfold eta
    linarith only [hh,hδ]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 3368 hm) (global_comparison he hhalf)

lemma limit_le_cutoff (hδ : 0 < δ) : limit δ ≤ cutoff δ := by
  have hh : powerIndex δ ≤ oldIndex (eta δ) := by have := power_comparison hδ;omega
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left hm 50)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left ht 3)
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hc

lemma mem_finite_list {n : ℕ} :
    t ∈ candidates n ↔ Admissible t ∧ t.2.2 < n := by
  simp only [candidates,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
    decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hab := h.1.2.2.1
  exact ⟨t.1,by omega,t.2.1,by omega,by rw [hab]⟩

lemma window_finite (δ : ℝ) : (window δ).Finite :=
  (candidates (limit δ)).finite_toSet.subset (fun _ => mem_finite_list.mpr)

lemma old_greatest (δ : ℝ) : IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  have hf : (cut δ).Finite :=
    (candidates (cutoff δ)).finite_toSet.subset (fun _ => mem_finite_list.mpr)
  have h₂ : 2 < cutoff δ := Nat.le_pow (show 0 < heightThreshold (eta δ) from pow_pos (by decide) _)
  have hne : (cut δ).Nonempty := ⟨(1,1,2),by decide,h₂⟩
  have hh := hf.image (ratio δ)
  exact ⟨(hne.image _).csSup_mem hh,fun _ => le_csSup hh.bddAbove⟩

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

theorem least (hδ : 0 < δ) : IsLeast (multipliers δ) (optimum δ) := by
  have hr {u : RawTriple} {C : ℝ} :
      ratio δ u ≤ C ↔ (u.2.2 : ℝ) ≤ C * (radical (u.1*u.2.1*u.2.2) : ℝ)^(1+δ) :=
    div_le_iff₀ (rpow_pos_of_pos (rad_pos _) _)
  constructor
  · exact fun _ _ _ ht => hr.mp (global_upper hδ ht)
  · intro C hC
    obtain ⟨⟨a,b,c⟩,ht,e⟩ := (greatest hδ).1
    rw [← e]
    exact hr.mpr (hC a b c ht.1)

#print axioms ratio_strict
#print axioms localize
#print axioms greatest
#print axioms least

end ABCHeight.Joint
