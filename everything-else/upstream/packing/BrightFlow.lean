import BrightLogisticCalculus

/-!
# A real quantile coordinate with polynomial speed

A bounded positive change to the speed of the logistic flow gives an
increasing coordinate on (0,1). Later calculations use polynomial
integrals on this fixed interval.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

structure Flow where
  z : ℝ → ℝ
  p : ℝ → ℝ
  pos : ∀ x, 0 < z x
  lt : ∀ x, z x < 1
  bot : Tendsto z atBot (𝓝 0)
  top : Tendsto z atTop (𝓝 1)
  deriv : ∀ x, HasDerivAt z (p x) x
  speed : ∀ x, 0 < p x
  cont : Continuous p

namespace Flow

variable (f : Flow)

lemma continuous : Continuous f.z :=
  continuous_iff_continuousAt.mpr fun x => (f.deriv x).continuousAt

lemma mem (x : ℝ) : f.z x ∈ Icc (0 : ℝ) 1 := ⟨(f.pos x).le, (f.lt x).le⟩

theorem density : Density f.p := by
  have h := Logistic.full_integrable f.deriv f.cont (fun x => (f.speed x).le) f.bot f.top
  exact ⟨f.cont.measurable, fun x => (f.speed x).le, h.1, by simpa using h.2⟩

def reflected : Flow where
  z x := 1 - f.z (-x)
  p x := f.p (-x)
  pos x := sub_pos.mpr (f.lt _)
  lt x := sub_lt_self _ (f.pos _)
  bot := by
    simpa only [Function.comp_def, sub_self] using
      (f.top.comp tendsto_neg_atBot_atTop).const_sub 1
  top := by
    simpa only [Function.comp_def, sub_zero] using
      (f.bot.comp tendsto_neg_atTop_atBot).const_sub 1
  deriv x := by
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using!
      (((f.deriv (-x)).comp x (hasDerivAt_id' x).neg).const_sub 1)
  speed x := f.speed _
  cont := f.cont.comp continuous_neg

end Flow

lemma inverse_scale {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ t, 1 / 2 ≤ g t) :
    ∃ S : ℝ ≃o ℝ, ∀ x, HasDerivAt S (g (S x))⁻¹ x := by
  let T (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hd (x : ℝ) : HasDerivAt T (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hT : Continuous T := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ht : T 0 = 0 := by simp [T]
  have hgp (x : ℝ) : 0 < g x := by linarith [hp x]
  have hs := strictMono_of_hasDerivAt_pos hd hgp
  have hm : Monotone (fun x => T x - x / 2) :=
    monotone_of_hasDerivAt_nonneg (f' := fun x => g x - 1 / 2)
      (fun x => (hd x).sub ((hasDerivAt_id' x).div_const 2))
      (fun x => sub_nonneg.mpr (hp x))
  have hu : Function.Surjective T := by
    intro y
    rcases le_total 0 y with hy | hy
    · have h : 0 ≤ 2 * y := by linarith
      obtain ⟨x, _, he⟩ := intermediate_value_Icc h hT.continuousOn
        (show y ∈ Icc (T 0) (T (2*y)) from ⟨by linarith, by linarith [hm h]⟩)
      exact ⟨x, he⟩
    · have h : 2 * y ≤ 0 := by linarith
      obtain ⟨x, _, he⟩ := intermediate_value_Icc h hT.continuousOn
        (show y ∈ Icc (T (2*y)) (T 0) from ⟨by linarith [hm h], by linarith⟩)
      exact ⟨x, he⟩
  let U := hs.orderIsoOfSurjective T hu
  refine ⟨U.symm, fun x => HasDerivAt.of_local_left_inverse
    U.symm.continuous.continuousAt (hd (U.symm x)) (hgp _).ne' ?_⟩
  exact Eventually.of_forall U.apply_symm_apply

theorem exists_flow {W : ℝ → ℝ} (hc : Continuous W)
    (hw : ∀ z ∈ Icc (0 : ℝ) 1, 0 < W z ∧ W z ≤ 2) :
    ∃ f : Flow, ∀ x, f.p x = f.z x * (1 - f.z x) * W (f.z x) := by
  have h (x : ℝ) := hw (Logistic.F x) ⟨(Logistic.F_pos x).le, (Logistic.F_lt x).le⟩
  have hi : Continuous (fun t => (W (Logistic.F t))⁻¹) :=
    (hc.comp Logistic.cont_F).inv₀ (fun t => (h t).1.ne')
  obtain ⟨S, hS⟩ := inverse_scale hi (fun t => by
    exact one_div_le_one_div_of_le (h t).1 (h t).2 |>.trans_eq (one_div _))
  let p := fun x => Logistic.p (S x) * W (Logistic.F (S x))
  have hd (x : ℝ) : HasDerivAt (Logistic.F ∘ S) (p x) x := by
    have hh := hS x
    rw [inv_inv] at hh
    exact (Logistic.deriv_F (S x)).comp x hh
  exact ⟨⟨Logistic.F ∘ S, p, fun _ => Logistic.F_pos _, fun _ => Logistic.F_lt _,
    Logistic.bot_F.comp S.tendsto_atBot, Logistic.top_F.comp S.tendsto_atTop,
    hd, fun x => mul_pos (Logistic.p_pos _) (h _).1,
    (Logistic.cont_p.comp S.continuous).mul
      (hc.comp (Logistic.cont_F.comp S.continuous))⟩, fun _ => rfl⟩

end BrightABC.Quantile
