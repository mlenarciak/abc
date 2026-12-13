module

/- Adapted from OpenAI's openai/math, revision 0a7d702, Apache-2.0.
   See ABC/Rational/{Agreement,ResidualBounds,Split}.lean and
   ABC/Effective/Rational/Certificates.lean. The nominal quota varies
   with the direction. All degree, energy and jet bounds retain T. -/

public import QuadForm
public import QuadLine
import QuadCount
import all OAI.NumberTheory.ABC.Effective.Rational.Certificates
import all OAI.NumberTheory.ABC.Rational.Agreement
import all OAI.NumberTheory.ABC.Rational.Residual
import all OAI.NumberTheory.ABC.Rational.ResidualBounds
import all OAI.NumberTheory.ABC.Rational.Split
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Residual.Budget

noncomputable section

namespace ABCHeight.Quad

variable [WeakSide]

open OAI.NumberTheory OAI.NumberTheory.ABC MvPolynomial Filter
open ABC.Witt ABC.Vanishing ABC.Count ABC.Residual ABC.Split
open ABC.Rational ABC.Rational.Representatives ABC.Effective.Rational

variable {p s T E : ℕ} {u ρ : ℝ} {σ ι : Type}

/-- The truncated integer power is paid for even after charging e*s times
the jet radius. The inequality for the third direction uses a fraction of T rounded
down only when its rate is nonnegative. -/
private theorem dirQuota (h : s * ρ ≤ u) (ℓ : Fin 3) (i : Fin E) :
    let D := T * (p : ℝ) ^ (s-1)
    (powers p s (charge u ℓ) (nominal T u ℓ) i : ℝ) ≤
      max 0 ((if axis ℓ = 2 then ((powIdx i:ℝ)-1)*(1/(divisor u:ℝ)) +
              ((powIdx i:ℝ)-2)*(1/14-(1/(divisor u:ℝ))/2) else (1/2-3*u)*powIdx i-1) * D -
        (powIdx i * (s : ℝ)) * (ρ * D)) := by
  intro D
  unfold powers quota
  let r := ((powIdx i:ℝ)-1)/2 - 2*charge u ℓ*powIdx i
  by_cases hr : 0 ≤ r
  · have hb : (nominal T u ℓ:ℝ)*r ≤
        T * ((if axis ℓ = 2 then ((powIdx i:ℝ)-1)*(1/(divisor u:ℝ)) +
              ((powIdx i:ℝ)-2)*(1/14-(1/(divisor u:ℝ))/2) else (1/2-3*u)*powIdx i-1) -
          u * powIdx i) := by
      simp only [axis_eq]
      by_cases h2 : ℓ = weak
      · have ht : ((2*T/7:ℕ):ℝ) ≤ 2*(T:ℝ)/7 := by
          rw [le_div_iff₀ (by norm_num : (0:ℝ) < 7)]
          exact_mod_cast Nat.div_mul_le_self (2*T) 7
        rw [nominal,ite_eq_left h2,ite_eq_left h2]
        refine (mul_le_mul_of_nonneg_right ht hr).trans ?_
        unfold r charge
        rw [ite_eq_left h2]
        exact le_of_eq (by ring)
      · rw [nominal,ite_eq_right h2,ite_eq_right h2,Nat.cast_mul,Nat.cast_ofNat]
        unfold r charge
        rw [ite_eq_right h2]
        exact le_of_eq (by ring)
    apply le_max_of_le_right
    rw [Nat.cast_mul,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left
      ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)).trans hb) (by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_left h
      (show 0 ≤ powIdx i * D by unfold D; positivity)
    unfold D at *
    linarith only [he]
  · have hn := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α:=ℝ) (nominal T u ℓ)) (not_le.mp hr).le
    rw [Nat.floor_eq_zero.mpr (hn.trans_lt zero_lt_one),mul_zero,Nat.cast_zero]
    exact le_max_left _ _

variable [Fact p.Prime] [NeZero s]

private def dirRep (F : Form σ E) (u ρ : ℝ) (T : ℕ)
    (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) : WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s-1))) powIdx
      (powers p s (charge u ℓ) (nominal T u ℓ)) (pull (p := p) (fromDir ℓ) f))

variable {f : WP (Fin 2) s (ZMod p)}

private theorem dirJet (F : Form σ E) (hp : E < p) (h : s*ρ ≤ u)
    (ℓ : Fin 3)
    (hf : EndOrder p u (1/(divisor u:ℝ)) (recovery u+u) (T * (p:ℝ)^(s-1)) (axis ℓ) (pull (p := p) (fromDir ℓ) f))
    (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (Witt.shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s-1))) (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota (charge u ℓ) (nominal T u ℓ) i) *
        dirRep F u ρ T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota (charge u ℓ) (nominal T u ℓ) i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s (charge u ℓ) (nominal T u ℓ) i := by
    rw [powers,pow_mul,base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, dirRep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract ABC.Vanishing.stability powIdx_pos less
    (fun i => hf.2 _ (powIdx_pos i) (less i)) (dirQuota h ℓ)

/-- Only direction 0 uses the cheaper coordinate. The relaxed weight
threshold requires a larger degree allowance precisely when weak=0. -/
private theorem dirDegree (F : Form σ E) (ℓ : Fin 3)
    (hd : Deg (wt p) (T * (p:ℝ)^(s-1)) (pull (p := p) (fromDir ℓ) f))
    (hf : EndOrder p u (1/(divisor u:ℝ)) (recovery u+u) (T * (p:ℝ)^(s-1)) (axis ℓ) (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu (rateLoss u) ℓ * T -
        ∑ i, (quota (charge u ℓ) (nominal T u ℓ) i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s-1)) (dirRep F u ρ T f ℓ) := by
  have hμ : F.mu (rateLoss u) ℓ = F.K - ((F.K:ℝ) - Representatives.rate F ℓ) *
      (if axis ℓ = 2 then recovery u+u-u else 1/2-2*u) := by
    rw [mu_eq]
    by_cases h : ℓ = 0
    · subst ℓ
      simp only [axis_eq, rateLoss, eq_comm (a:=weak) (b:=0)]
      split <;> ring
    · simp [Representatives.rate,h]
  unfold dirRep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  have hres := deg_residual_cheaper (e := powIdx) (g := fun i => (F.n ℓ i:ℝ))
    (by positivity) (Representatives.rate_le F ℓ) le_rfl hd hf.1
    (k_le_rate F ℓ) (ρ * (T * (p : ℝ) ^ (s-1))) (powers p s (charge u ℓ) (nominal T u ℓ))
  refine Deg.mono hres ?_
  apply le_of_eq
  conv_rhs => rw [hμ,sub_mul,Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers,Nat.cast_mul,Nat.cast_pow]
    ring

/-- Quad the ordinary factors using the true degree T even when
the third nominal degree is strictly below ⌊ρT⌋. -/
private theorem mixed [Fintype σ] (F : Form σ E) (z : ι → σ → ℤ)
    (hz : ∀ i, IsLabel F (z i)) (hp : E < p) (h : s*ρ ≤ u) (hρ : ρ ≤ 1)
    (hf : Fintype.card σ ≤ T)
    (hdeg0 : Deg (wt p) (T*(p:ℝ)^(s-1)) f)
    (hend : ∀ ℓ, EndOrder p u (1/(divisor u:ℝ)) (recovery u+u) (T*(p:ℝ)^(s-1)) (axis ℓ) (pull (p:=p) (fromDir ℓ) f)) :
    let J := ⌊ρ * T⌋₊
    let D := T * P p s
    let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
    ∀ ℓ, ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s+2)*D) B ∧
      B.totalDegree + J ≤ width F u T J ℓ ∧
      ∀ i, Rect (zw i) (ρ * D) J
        (ordShift (center (zw i))
          (ordinary (map (Int.castRingHom _) (F.h (charge u ℓ) (nominal T u ℓ) J ℓ)) * B))
        (C (common F f)) := by
  intro J D zw ℓ
  have hP : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hP
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw : ((s:ℝ)-1)*D + Fintype.card σ * P p s + P p s * (2 * J) ≤
      (s+2)*D := by
    calc
      _ ≤ ((s:ℝ)-1)*D + T*P p s + P p s * (2*T) := by gcongr
      _ = _ := by unfold D; ring
  have hdeg := deg_pull (p:=p) (fromDir ℓ) hdeg0
  have hM := dirDegree (ρ:=ρ) F ℓ hdeg (hend ℓ)
  have hE : Deg (energy p) (((s:ℝ)-1)*D) (dirRep F u ρ T f ℓ) := by
    unfold dirRep
    exact (deg_residual_energy hdeg.to_energy _ _).waeval_energy (energy_inputs F ℓ)
  have hjet (i : ι) := dirJet F hp h ℓ (hend ℓ) (zw i) (low_inc F ℓ _ (hz i).1)
  simp only [evalU_eq] at hjet
  have hg (e : Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B,hW,ht,hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B,hW,Nat.add_le_add ht hJ,fun i => ?_⟩
  conv => enter [4,2,1,2]; simp only [Form.h,map_prod,map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hjet i).symm

/-- A nonvanishing directional line supplies a simultaneous certificate
for all finite families of labels with arbitrary degree-compatible forms. -/
public theorem cert_input (line : LineInput) : CertInput := by
  intro σ ι hσ hdec hfinite s T E hs u ρ hu hM hT _ hρ h F z hz haxis
  obtain ⟨hk,hk₁,hk₂,_⟩ := order_data hM
  have hθ : 1/(divisor u:ℝ) = 2*Real.log (order s)/(13*(order s:ℝ)) := by
    rw [hu,divisor_eq hM,one_div,inv_div]
  have hn := line hu hM hk₁ hk₂ rfl hθ hT
  let v i ℓ := eval (z i) (F.a ℓ)
  have he : ∀ᶠ p : ℕ in atTop, ∀ i ℓ, (v i ℓ : ZMod p) ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun ℓ => eventual_nonzero ((hz i).2 ℓ)
  filter_upwards [eventually_gt_atTop E, hn, he] with p hp haux hne
  intro inst i
  obtain ⟨f,hdeg0,hf₀,hhit⟩ := haux (fun j => fromDir (axis j)) (compatible weak)
    (fun j => fromDir_rightInverse (axis j)) (v i 0 : W p s (ZMod p)) (v i 1)
    (by rw [map_intCast]; exact hne i 1)
    (fun j => direction_ne (v i) (hz i).1 (hne i) (axis j))
  have hf (ℓ : Fin 3) : EndOrder p u (1/(divisor u:ℝ)) (recovery u+u) (T*(p:ℝ)^(s-1)) (axis ℓ)
      (pull (p:=p) (fromDir ℓ) f) := by
    have hg := hf₀ (axis ℓ)
    simp only [axis_axis] at hg
    refine ⟨hg.1.mono ?_,hg.2⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hu]
    rw [recovery_eq hM]
    split <;> exact le_of_eq (by ring)
  have hΦ : waeval (p:=p) (A:=ZMod p) (fun j => z i j) (common F f) ≠ 0 := by
    rw [common_eval]
    exact hhit
  let J := ⌊ρ*T⌋₊
  let D := T*(p:ℝ)^(s-1)
  have hall := mixed F z hz hp h hρ haxis hdeg0 hf
  choose B hw ht hrect using hall
  obtain ⟨A,ha,hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h (charge u ℓ) (nominal T u ℓ) J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t=ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C (common F f)) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro j ℓ t I m
    rw [Matrix.map_apply,probe_apply]
    by_cases q : t=ℓ
    · rw [ite_eq_left q,ite_eq_left q]
      exact pair_cast (z j) (F.h (charge u ℓ) (nominal T u ℓ) J ℓ) I.val m.val
    · rw [ite_eq_right q,ite_eq_right q,zero_mul,coeff_zero_apply,Int.cast_zero,map_zero]
  · intro j ℓ
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
    rw [←map_mul]
    exact hrect ℓ j
  · change ((s:ℝ)+2)*D + ρ*D ≤ _
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hρ]) (by unfold D; positivity)

#print axioms cert_input

end ABCHeight.Quad
