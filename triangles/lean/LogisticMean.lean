import Mathlib

/-!
# An averaging inequality for the logistic law

The squared distance between two half-line indicators integrates to
the distance between their endpoints. Centering the indicators at
the logistic distribution bounds the mean pairwise distance using
only the one-point costs. All integrals used here are over compact
intervals. The proof does not need a limit at either end of the line.
-/

namespace TriangleCount.Logistic

open MeasureTheory Real
open scoped Interval
noncomputable section

def F (u : ℝ) := exp u / (1 + exp u)
def cost (u : ℝ) := log (1 + exp u) + log (1 + exp (-u))
private def antideriv (u : ℝ) := log (1 + exp u) - F u
private def step (t x : ℝ) : ℝ := if t < x then 1 else 0
private def loss (t x : ℝ) : ℝ := (step t x - F x)^2
private def gap (s t x : ℝ) : ℝ := (step s x - step t x)^2

variable {a b s t : ℝ}

private theorem cont : Continuous F := by
  unfold F
  exact continuous_exp.div (continuous_const.add continuous_exp) (fun u => by positivity)

theorem symm (u : ℝ) : F (-u) = 1 - F u := by
  unfold F
  rw [Real.exp_neg]
  field_simp
  ring

private theorem nonneg (u : ℝ) : 0 ≤ antideriv u := by
  have hh := log_le_sub_one_of_pos (show 0 < (1 + exp u)⁻¹ by positivity)
  rw [log_inv] at hh
  have he : F u = 1 - (1 + exp u)⁻¹ := by unfold F; field_simp; ring
  unfold antideriv
  linarith only [hh,he]

private theorem derivative (u : ℝ) : HasDerivAt antideriv (F u ^ 2) u := by
  have hn : 1 + exp u ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp u).const_add (1:ℝ)
  have he : F u ^ 2 = exp u / (1 + exp u) -
      (exp u * (1 + exp u) - exp u * exp u) / (1 + exp u) ^ 2 := by
    unfold F
    field_simp
    ring
  rw [he]
  exact (h.log hn).sub ((Real.hasDerivAt_exp u).div h hn)

private theorem step_int (t a b : ℝ) : IntervalIntegrable (step t) volume a b := by
  have h : Monotone (step t) := by
    intro x y he
    unfold step
    split_ifs <;> norm_num
    linarith
  exact h.intervalIntegrable

private theorem loss_int (t a b : ℝ) : IntervalIntegrable (loss t) volume a b := by
  have hh : loss t = fun x => step t x - step t x * (2 * F x) + F x ^ 2 := by
    funext x
    unfold loss step
    split <;> ring
  rw [hh]
  have h := step_int t a b
  exact (h.sub (h.mul_continuousOn (continuous_const.mul cont).continuousOn)).add
    ((cont.pow 2).intervalIntegrable a b)

private theorem loss_le (ha : a ≤ t) (hb : t ≤ b) :
    (∫ x in a..b, loss t x) ≤ cost t - 1 := by
  have left : (∫ x in a..t, loss t x) = antideriv t - antideriv a := by
    calc
      _ = ∫ x in a..t, F x ^ 2 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [Set.uIoc_of_le ha] at hx
        simp [loss,step,not_lt.mpr hx.2]
      _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => derivative x) ((cont.pow 2).intervalIntegrable ..)
  have right : (∫ x in t..b, loss t x) = -antideriv (-b) - -antideriv (-t) := by
    calc
      _ = ∫ x in t..b, F (-x) ^ 2 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [Set.uIoc_of_le hb] at hx
        simp [loss,step,hx.1,symm x]
      _ = _ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => -antideriv (-u)) (fun x _ => ?_)
          (((cont.comp continuous_neg).pow 2).intervalIntegrable ..)
        simpa [Function.comp_def,Pi.neg_def] using ((derivative (-x)).comp x (hasDerivAt_id' x).neg).neg
  have hs : antideriv t + antideriv (-t) = cost t - 1 := by
    unfold antideriv cost
    rw [symm t]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (loss_int t a t) (loss_int t t b),
    left,right,← hs]
  linarith only [nonneg a,nonneg (-b)]

private theorem gap_eq (s t : ℝ) : gap s t = fun x => step (min s t) x - step (max s t) x := by
  funext x
  unfold step gap
  simp only [step,min_lt_iff,max_lt_iff]
  split_ifs <;> norm_num <;> tauto

private theorem gap_int (s t a b : ℝ) : IntervalIntegrable (gap s t) volume a b := by
  rw [gap_eq]
  exact (step_int ..).sub (step_int ..)

private theorem integral_step (ha : a ≤ t) (hb : t ≤ b) :
    (∫ x in a..b, step t x) = b-t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (step_int t a t) (step_int t t b)]
  have he : (∫ x in a..t, step t x) = ∫ _ in a..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [Set.uIoc_of_le ha] at hx
    simp [step,not_lt.mpr hx.2]
  have he' : (∫ x in t..b, step t x) = ∫ _ in t..b, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [Set.uIoc_of_le hb] at hx
    simp [step,hx.1]
  rw [he,he',intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp

private theorem integral_gap (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (∫ x in a..b, gap s t x) = |s-t| := by
  rw [gap_eq,intervalIntegral.integral_sub (step_int ..) (step_int ..),
    integral_step (le_min hs.1 ht.1) ((min_le_left ..).trans hs.2),
    integral_step (hs.1.trans (le_max_left ..)) (max_le hs.2 ht.2)]
  rcases le_total s t with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

variable {ι : Type*}

private theorem finite_variance (I : Finset ι) (w : ι → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, (w i - w j)^2 ≤ 2*(I.card:ℝ) * ∑ i ∈ I, (w i)^2 := by
  have he : ∑ i ∈ I, ∑ j ∈ I, (w i - w j)^2 =
      2*(I.card:ℝ) * ∑ i ∈ I, (w i)^2 - 2*(∑ i ∈ I, w i)^2 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [he]
  exact sub_le_self _ (by positivity)

private theorem pairwise (I : Finset ι) (v : ι → ℝ) (x : ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, gap (v i) (v j) x ≤ 2*(I.card:ℝ) * ∑ i ∈ I, loss (v i) x := by
  simpa only [gap,loss,sub_sub_sub_cancel_right] using
    finite_variance I (fun i => step (v i) x - F x)

private theorem sum_int (I : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ I, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ I, f i x) volume a b := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum I h

/-- Scalar distance bound on the entire finite sample, including repeated values. -/
theorem mean_distance (I : Finset ι) (v : ι → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, |v i - v j| ≤ 2*(I.card:ℝ) * ∑ i ∈ I, (cost (v i) - 1) := by
  let R := ∑ i ∈ I, |v i|
  have hR : -R ≤ R := neg_le_self (by unfold R; positivity)
  have hv : ∀ i ∈ I, v i ∈ Set.Icc (-R) R := by
    intro i hi
    exact abs_le.mp (Finset.single_le_sum (f:=fun i => |v i|) (fun j _ => abs_nonneg _) hi)
  have hg (i : ι) := sum_int (a := -R) (b := R) I (fun j => gap (v i) (v j))
    (fun j _ => gap_int ..)
  have hu := sum_int (a := -R) (b := R) I (fun i => loss (v i)) (fun _ _ => loss_int ..)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∫ x in -R..R, gap (v i) (v j) x := by
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        (integral_gap (hv i hi) (hv j hj)).symm
    _ = ∫ x in -R..R, ∑ i ∈ I, ∑ j ∈ I, gap (v i) (v j) x := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hg i)]
      exact Finset.sum_congr rfl fun i _ =>
        (intervalIntegral.integral_finsetSum (f := fun j => gap (v i) (v j))
          (fun _ _ => gap_int ..)).symm
    _ ≤ ∫ x in -R..R, 2*(I.card:ℝ) * ∑ i ∈ I, loss (v i) x :=
      intervalIntegral.integral_mono_on hR (sum_int I _ (fun i _ => hg i))
        (hu.const_mul _) (fun x _ => pairwise I v x)
    _ = 2*(I.card:ℝ) * ∑ i ∈ I, ∫ x in -R..R, loss (v i) x := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (f := fun i => loss (v i)) (fun _ _ => loss_int ..)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i hi => loss_le (hv i hi).1 (hv i hi).2)) (by positivity)

variable {κ : Type*}

def dist (J : Finset κ) (u v : κ → ℝ) := ∑ k ∈ J, |u k - v k|

private theorem total_distance (I : Finset ι) (J : Finset κ) (v : ι → κ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, dist J (v i) (v j) ≤
      2*(I.card:ℝ) * ∑ i ∈ I, ∑ k ∈ J, (cost (v i k) - 1) := by
  let N := (I.card:ℝ)
  calc
    _ = ∑ k ∈ J, ∑ i ∈ I, ∑ j ∈ I, |v i k - v j k| := by
      unfold dist
      rw [Finset.sum_comm (s := J)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ k ∈ J, 2*N * ∑ i ∈ I, (cost (v i k) - 1) :=
      Finset.sum_le_sum (fun k _ => mean_distance I (fun i => v i k))
    _ = 2*N * ∑ i ∈ I, ∑ k ∈ J, (cost (v i k) - 1) := by
      rw [← Finset.mul_sum,Finset.sum_comm]

/-- A fixed fraction of the sample is close to a single member.
The estimate applies again to any nonempty subset. -/
theorem many_near {I : Finset ι} {J : Finset κ} (hI : I.Nonempty) (hJ : J.Nonempty)
    {δ : ℝ} (v : ι → κ → ℝ)
    (hv : ∀ i ∈ I, ∑ k ∈ J, cost (v i k) ≤ (2+δ)*J.card) :
    ∃ i ∈ I, δ*I.card ≤ (1+2*δ) *
      ((I.filter (fun j => dist J (v i) (v j) ≤ (2+4*δ)*J.card)).card:ℝ) := by
  let r := (J.card:ℝ)
  let N := (I.card:ℝ)
  have hr : 0 < r := by unfold r; exact_mod_cast Finset.card_pos.mpr hJ
  have hn : 0 < N := by unfold N; exact_mod_cast Finset.card_pos.mpr hI
  have total : ∑ i ∈ I, ∑ j ∈ I, dist J (v i) (v j) ≤ ∑ _i ∈ I, N*((2+2*δ)*r) := by
    calc
      _ ≤ 2*N * ∑ i ∈ I, ∑ k ∈ J, (cost (v i k) - 1) := total_distance I J v
      _ ≤ 2*N * ∑ _i ∈ I, ((2+δ)*r-r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
        exact sub_le_sub (hv i hi) le_rfl
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,N]; ring
  obtain ⟨i,hi,h⟩ := Finset.exists_le_of_sum_le hI total
  let D := (2+4*δ)*r
  let near := fun j => dist J (v i) (v j) ≤ D
  classical
  have hb : N*D ≤ N*((2+2*δ)*r) + ((I.filter near).card:ℝ)*D := by
    calc
      _ = ∑ _j ∈ I, D := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ I, (dist J (v i) (v j) + if near j then D else 0) := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact le_add_of_nonneg_left (by unfold dist; positivity)
        · rw [add_zero]
          exact le_of_not_ge (by assumption)
      _ = ∑ j ∈ I, dist J (v i) (v j) + ((I.filter near).card:ℝ)*D := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := add_le_add_left h _
  refine ⟨i,hi,?_⟩
  change δ*N ≤ (1+2*δ) * ((I.filter near).card:ℝ)
  apply le_of_mul_le_mul_right _ hr
  unfold D at hb
  linarith only [hb]

/-- The finite weight inequality for separated centres in Corollary 7.4. -/
theorem packing_weight {I : Finset ι} (J : Finset κ) {s : ℝ} (hs : 0 ≤ s)
    (v : ι → κ → ℝ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2*s ≤ dist J (v i) (v j)) :
    ∑ i ∈ I, max ((J.card:ℝ) + s - ∑ k ∈ J, cost (v i k)) 0 ≤ s := by
  classical
  let w (i : ι) := (J.card:ℝ) + s - ∑ k ∈ J, cost (v i k)
  have raw (T : Finset ι) (hT : T ⊆ I) : ∑ i ∈ T, w i ≤ s := by
    rcases T.eq_empty_or_nonempty with h | h
    · simpa only [h, Finset.sum_empty] using hs
    have hn : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
    have row (i : ι) (hi : i ∈ T) :
        (T.card:ℝ) * (2*s) ≤ (∑ j ∈ T, dist J (v i) (v j)) + 2*s := by
      calc
        _ = ∑ _j ∈ T, 2*s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ T, (dist J (v i) (v j) + if i = j then 2*s else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          split
          · exact le_add_of_nonneg_left (by unfold dist; positivity)
          · rw [add_zero]
            exact hsep i (hT hi) j (hT hj) (by assumption)
        _ = _ := by simp [Finset.sum_add_distrib, hi]
    have lo := Finset.sum_le_sum row
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at lo
    have up := total_distance T J v
    have hw : ∑ i ∈ T, w i =
        (T.card:ℝ)*s - ∑ i ∈ T, ∑ k ∈ J, (cost (v i k) - 1) := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    rw [hw]
    apply le_of_mul_le_mul_left _ hn
    linarith only [lo, up]
  change ∑ i ∈ I, max (w i) 0 ≤ s
  have pos (i : ι) : max (w i) 0 = if 0 < w i then w i else 0 := by
    split
    · exact max_eq_left (le_of_lt (by assumption))
    · exact max_eq_right (le_of_not_gt (by assumption))
  simp_rw [pos]
  rw [← Finset.sum_filter]
  exact raw _ (Finset.filter_subset ..)

end
end TriangleCount.Logistic

#print axioms TriangleCount.Logistic.mean_distance
#print axioms TriangleCount.Logistic.many_near
#print axioms TriangleCount.Logistic.packing_weight
