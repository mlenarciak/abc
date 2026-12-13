import BrightTranslates

/-!
# Upper density in arbitrary translated windows

The result controls actual covered Lebesgue volume. The ℓ₁ balls all have
radius r / 2. A packing means that their centers are separated by r.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BrightABC.Translate

variable {I J : Type} [Fintype I]

def body (z : I → ℝ) (r : ℝ) : Set (I → ℝ) :=
  {x | taxi x z ≤ r/2}

def box (c : I → ℝ) (T : ℝ) : Set (I → ℝ) :=
  {x | ∀ i, |x i - c i| ≤ T}

lemma body_volume [Nonempty I] (z : I → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (body z r) = ENNReal.ofReal (r ^ Fintype.card I / (Fintype.card I).factorial) := by
  let S := {x : I → ℝ | ∑ i, |x i| ≤ r/2}
  have e : body z r = (fun x => x + -z) ⁻¹' S := by
    ext x
    simp [body, S, taxi, sub_eq_add_neg]
  have hg : Real.Gamma (1+1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  have hh := volume_sum_rpow_le I (p := 1) le_rfl (r/2)
  rw [e, measure_preimage_add_right]
  simp only [Real.rpow_one, div_one, hg, mul_one, Gamma_nat_eq_factorial] at hh
  rw [hh, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_div_assoc, ← mul_pow]
  ring

lemma box_volume (c : I → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    MeasureTheory.volume.real (box c T) = (2 * T) ^ Fintype.card I := by
  have e : box c T = (fun x => x + -c) ⁻¹' cube T := by
    ext x
    change (∀ i, |x i - c i| ≤ T) ↔ ((∀ i, -T ≤ x i + -c i) ∧ (∀ i, x i + -c i ≤ T))
    simp [abs_le, sub_eq_add_neg, forall_and]
  rw [Measure.real_def, e, measure_preimage_add_right]
  exact cube_volume hT

def Occupied (N : ℕ) (D : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N →
    ∀ r : ℝ, 0 < r → ∀ᶠ T : ℝ in atTop,
      ∀ (c : I → ℝ) (J : Type) (x : J → I → ℝ),
        (∀ i j, i ≠ j → r ≤ taxi (x i) (x j)) →
        MeasureTheory.volume.real (box c T ∩ ⋃ j, body (x j) r) ≤ D ^ N * MeasureTheory.volume.real (box c T)

def Covered (D : ℝ) : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ N : ℕ in atTop, Occupied N (D*a)

lemma hit {c z y : I → ℝ} {T r : ℝ} (hy : y ∈ box c T) (hz : y ∈ body z r) :
    z ∈ box c (T + r/2) := by
  intro i
  have hh : |y i - z i| ≤ r / 2 :=
    (Finset.single_le_sum (f := fun j => |y j - z j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hz
  have hi := abs_le.mp (hy i)
  have hj := abs_le.mp hh
  exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩

theorem covered_in_box [Nonempty I] {r T : ℝ} (hr : 0 < r)
    (x : J → I → ℝ) (c : I → ℝ) {C : ℝ}
    (h : ∀ (L : Type) [Fintype L] (e : L → J), Function.Injective e →
      (∀ j, x (e j) ∈ box c (T + r/2)) → (Fintype.card L : ℝ) * r ^ Fintype.card I ≤ C) :
    MeasureTheory.volume.real (box c T ∩ ⋃ j, body (x j) r) ≤ C / (Fintype.card I).factorial := by
  let U := {j | x j ∈ box c (T + r/2)}
  have hU : U.Finite := by
    by_contra hi
    obtain ⟨n, hn⟩ := exists_nat_gt (C / r ^ Fintype.card I)
    obtain ⟨u, hu, he⟩ := Set.Infinite.exists_subset_card_eq hi n
    have hh := h u Subtype.val Subtype.val_injective (fun i => hu i.property)
    rw [Fintype.card_coe, he] at hh
    exact ((div_lt_iff₀ (by positivity)).mp hn).not_ge hh
  let : Fintype U := hU.fintype
  let f := fun j : U => body (x j.val) r
  have he : box c T ∩ (⋃ j, body (x j) r) ⊆ ⋃ j, f j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy.2
    exact mem_iUnion.mpr ⟨⟨j, hit hy.1 hj⟩, hj⟩
  have hf : MeasureTheory.volume (⋃ j, f j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_iUnion_fintype_le _ _)
    simp_rw [f, body_volume _ hr.le]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hp : 0 ≤ r ^ Fintype.card I / ((Fintype.card I).factorial : ℝ) := by positivity
  have hk := h U Subtype.val Subtype.val_injective (fun j => j.property)
  refine (measureReal_mono he hf).trans ((measureReal_iUnion_fintype_le f).trans ?_)
  simp only [Measure.real_def, f, body_volume _ hr.le, ENNReal.toReal_ofReal hp,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hk (by positivity)

theorem Bound.occupied {N : ℕ} {B D : ℝ} (hb : Bound N B)
    (hn : 0 < N) (hp : 0 < B) (hd : B < D) : Occupied N D := by
  intro I _ _ hI r hr
  have : Nonempty I := Fintype.card_pos_iff.mp (by rwa [hI])
  have ht : Tendsto (fun t : ℝ => t + r/2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually (hb I hI r hr), eventually_ge_atTop (B*r/2/(D-B)),
    eventually_gt_atTop 0] with T hw ht' ht0
  intro c J x hx
  have he : B * (2 * (T + r/2)) ≤ D * (2*T) := by
    nlinarith [(div_le_iff₀ (sub_pos.mpr hd)).mp ht']
  rw [box_volume c ht0.le, hI]
  refine (covered_in_box hr x c (C := B ^ N * N.factorial * (2 * (T+r/2)) ^ N) ?_).trans ?_
  · rw [hI]
    intro L _ e hin hy
    exact hw c L (fun j => x (e j)) hy (fun i j hij => hx _ _ (hin.ne hij))
  rw [hI, mul_right_comm, mul_div_cancel_right₀ _ (by positivity), ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

theorem Input.covered {D : ℝ} (h : Input D) (hd : 0 < D) : Covered D := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  filter_upwards [h b hb, eventually_gt_atTop 0] with n hn hn'
  exact hn.occupied hn' (mul_pos hd (one_pos.trans hb)) (mul_lt_mul_of_pos_left hba hd)

end BrightABC.Translate
