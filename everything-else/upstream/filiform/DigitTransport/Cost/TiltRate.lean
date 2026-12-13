module

/- Derived from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   A slanted numerical bound for a single support with at least beta n changes. -/

public import DigitTransport.Cost.Stack
public import DigitTransport.ScaleLogs
public import OAI.NumberTheory.ABC.Cost.Geometry
import DigitTransport.Cost.FinalNumbers

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport.Cost.TiltRate
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)

variable (σ : Scale)

/-- Budget for the log number of labels. -/
def labelCost := 43 * σ.n * σ.B

/-- Slant measured in units of the vertical displacement. -/
def u : ℝ := 3 * σ.S * σ.scene.t

private theorem t_pos : 0 < σ.scene.t := by
  change 0 < 1 / (384000000 * σ.S ^ 4 * σ.W)
  have hs := σ.S_pos
  have hw := σ.W_pos
  positivity

private theorem u_pos : 0 < u σ :=
  mul_pos (mul_pos (by norm_num) σ.S_pos) (t_pos σ)

theorem u_nonneg : 0 ≤ u σ := (u_pos σ).le

theorem u_le_g : u σ ≤ σ.scene.g := by
  have hs := σ.one_le_S
  have hw := σ.one_le_W
  rw [show σ.scene.g = 40000000 * σ.S ^ 3 * σ.W from rfl, u]
  calc
    _ ≤ 3 * σ.S * 1 := mul_le_mul_of_nonneg_left σ.scene.th.2 (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hw)
      exact mul_le_mul (by norm_num) (le_self_pow₀ hs (by decide)) (by positivity) (by positivity)

private theorem g_beta :
    σ.scene.g * σ.beta = 800 * σ.S^2 := by
  have hs := σ.S_pos
  have hw := σ.W_pos
  rw [show σ.scene.g = 40000000 * σ.S ^ 3 * σ.W from rfl, Scale.beta]
  field_simp
  ring

private lemma scaled_gap {r t : ℝ} (ht : 0 < t) (h : 11 ≤ r^2) (hr : 0 < r) :
    44 * (3*r*t) + (44 + 800*r^2) * (t^2 / (2*(3*r*t))) ≤ 267 * r * t := by
  field_simp
  linarith only [h]

/-- At the least supported density the effective mask cost involves
only g times beta. The same slant will serve every higher density. -/
theorem vertical_tilt :
    44 * Real.sqrt ((u σ)^2 + σ.scene.t^2) +
      (σ.scene.g * σ.beta) * (Real.sqrt ((u σ)^2 + σ.scene.t^2) - u σ) ≤
      267 * σ.S * σ.scene.t := by
  have h := (Scene.gap (b := σ.scene.t) (u_pos σ)).2
  have hg := mul_le_mul_of_nonneg_left h
    (mul_nonneg (zero_le_one.trans σ.scene.gone) σ.beta_pos.le)
  refine le_trans (b := 44 * u σ + (44 + σ.scene.g * σ.beta) *
    (σ.scene.t^2 / (2 * u σ))) (by linarith only [h,hg]) ?_
  rw [g_beta, u]
  apply scaled_gap (t_pos σ) _ σ.S_pos
  exact (by linarith only [σ.hS] : 11 ≤ σ.S).trans
    (le_self_pow₀ σ.one_le_S (by decide))


/-- The factor 2 in j/2 still leaves enough room to pay for all labels. -/
theorem rate_with_labels (j : ℝ) (hj : σ.beta * σ.n ≤ j) :
    labelCost σ + (j/2) * (-σ.kappa * σ.B) ≤ (j/2) * (-σ.lam * σ.B) := by
  have hs := σ.S_pos
  have hw := σ.W_pos
  have h₁ : σ.lam ≤ 1 := by
    refine (div_le_one (by positivity : 0 < 12 * σ.S^2)).mpr ?_
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ σ.one_le_S)
  have h₂ : 100 ≤ σ.kappa := by
    change 100 ≤ 4608000 * σ.S * σ.W
    have h := one_le_mul_of_one_le_of_one_le (σ.one_le_S) σ.one_le_W
    linarith only [h]
  have h₃ : σ.beta * σ.kappa = 2304/25 := by
    unfold Scale.beta Scale.kappa
    field_simp
    ring
  have h₄ : 86 ≤ σ.beta * (σ.kappa - σ.lam) := by
    have := mul_le_mul_of_nonneg_left (show 100 * σ.lam ≤ σ.kappa by linarith only [h₁,h₂])
      σ.beta_pos.le
    linarith only [this,h₃]
  have h₅ := mul_le_mul_of_nonneg_right hj
    (show 0 ≤ σ.kappa - σ.lam by linarith only [h₁,h₂])
  have h₆ : 86 * σ.n ≤ j * (σ.kappa - σ.lam) := by
    linarith only [h₅,mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg σ.n)]
  unfold labelCost
  linarith only [mul_le_mul_of_nonneg_right h₆ σ.B_pos.le]


private def saving : ℝ := 53 / (384000000 * σ.W * σ.S^3)

private lemma balance :
    267 * σ.S * σ.scene.t - σ.beta * (σ.lam/2) = -saving σ := by
  have hs := σ.S_pos
  have hw := σ.W_pos
  rw [show σ.scene.t = 1 / (384000000 * σ.S ^ 4 * σ.W) from rfl,
    Scale.beta, Scale.lam, saving]
  field_simp
  ring

private lemma product :
    saving σ * σ.B = 81408000000 * (σ.S^10 * σ.W^2 * packetScale σ.S) := by
  have hs := σ.S_pos
  have hw := σ.W_pos
  unfold saving Scale.B
  field_simp
  ring

private lemma loss (m j : ℝ) (hm' : m ≤ j * (σ.scene.g * σ.B))
    (hj : σ.beta * σ.n ≤ j) :
    let c := Real.sqrt ((u σ)^2 + σ.scene.t^2)
    (j/2) * (-σ.lam * σ.B) + c * (labelCost σ + (σ.n * σ.B + m)) - u σ * m ≤
      -(σ.n * (81408000000 * (σ.S^10 * σ.W^2 * packetScale σ.S))) := by
  let c := Real.sqrt ((u σ)^2 + σ.scene.t^2)
  have hc : u σ ≤ c := by
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).ge.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
  let d := σ.scene.g * (c-u σ) - σ.lam/2
  have h : 44*c + σ.beta*d ≤ -saving σ := by
    dsimp only [d,c]
    linarith only [vertical_tilt σ,balance σ]

  have hd : d ≤ 0 := by
    have hs := σ.S_pos
    have hw := σ.W_pos
    have hp : 0 < saving σ := by unfold saving; positivity
    refine nonpos_of_mul_nonpos_right ?_ σ.beta_pos
    linarith only [h,hp,show 0 ≤ c from Real.sqrt_nonneg _]
  have hj' : 44*c*σ.n + j*d ≤ -saving σ*σ.n := by
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg σ.n),
      mul_le_mul_of_nonpos_right hj hd]
  have hB := mul_le_mul_of_nonneg_right hj' σ.B_pos.le
  have hm := mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr hc)
  dsimp only [d,c] at hB hm ⊢
  unfold labelCost
  linarith only [hB,hm,congrArg (fun z : ℝ => σ.n * z) (product σ)]

private theorem net_rate :
    3 - 81408000000 * (σ.S^10 * σ.W^2 * packetScale σ.S) +
       8/5 * (σ.S^5 * σ.W * packetScale σ.S) +
       2 * Flat.width σ.scene.sites ≤ -σ.S^10 := by
  have hs := σ.one_le_S
  have hw := σ.one_le_W
  have hc := packetScale_pos σ.S
  have hh : σ.S^5 * σ.W * packetScale σ.S ≤ σ.S^10 * σ.W^2 * packetScale σ.S := by
    refine mul_le_mul_of_nonneg_right ?_ hc.le
    exact mul_le_mul (pow_le_pow_right₀ hs (by decide)) (le_self_pow₀ hw (by decide))
      (by positivity) (by positivity)
  have ht : σ.S^10 ≤ σ.S^10 * σ.W^2 * packetScale σ.S :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)).trans
      (le_mul_of_one_le_right (by positivity) (packetScale_one _))
  linarith only [hh,one_le_pow₀ (n := 10) hs,ht,Final.width σ,
    pow_le_pow_right₀ hs (show 6 ≤ 10 by decide)]


/-- A common slant for all supports. The final term covers the price
of summing over at most 4^n pairs of subsets. -/
theorem budget (x b v m j : ℝ)
    (haspect : v ≤ σ.n * (σ.S ^ 2 * packetScale σ.S / 25000000) + b)
    (hm : 0 ≤ m) (hm' : m ≤ j * (σ.scene.g * σ.B)) (hj : σ.beta * σ.n ≤ j) :
    (2 * σ.n + (j/2) * (-σ.lam * σ.B)) + (x + b) +
      Real.sqrt ((u σ)^2 + σ.scene.t^2) * (labelCost σ + (σ.n * σ.B + m)) + log 2 +
      ((1 + u σ) * b + (σ.scene.g - u σ) * (v + m)) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 10 +
      dist σ.scene.M σ.scene.T * m - Flat.width σ.scene.sites * (2 * σ.n) := by
  have he := mul_le_mul_of_nonneg_left haspect (sub_nonneg.mpr (u_le_g σ))
  have hs := σ.S_pos
  have hp := packetScale_pos σ.S
  have hu := u_nonneg σ
  have hu' : 0 ≤ u σ * (σ.n * (σ.S ^ 2 * packetScale σ.S / 25000000)) := by positivity
  have hw := mul_le_mul_of_nonneg_right σ.scene.mt.1 hm
  have hl := loss σ m j hm' hj
  dsimp only at hl
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  have hnet := mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)
  have hg : σ.scene.g = 40000000 * σ.S ^ 3 * σ.W := rfl
  rw [hg] at he hw ⊢
  linarith only [hn,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    hnet,he,hu',hw,hl]

#print axioms budget
end OAI.NumberTheory.ABC.DigitTransport.Cost.TiltRate
