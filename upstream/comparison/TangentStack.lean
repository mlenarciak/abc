module

public import OAI.NumberTheory.ABC.Cost.Scene
public import OAI.NumberTheory.ABC.Cost.StackBoundSpec
import all OAI.NumberTheory.ABC.Cost.StackBoundProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import Mathlib.Tactic

/-!
A quantitative version of the tangent argument for the four-site carrier.
Uses the upper, flat and extraction inequalities of OpenAI's StackBoundProof.
The final statement only refers to the public types.
-/

noncomputable section

namespace ABCHeight.Tangent

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.StackBound
open scoped Classical

variable {K α D V δ R C E : Type} [Field K] (P : PlanePrice (trivAV K))
  [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V] [Finite δ]
  [Nonempty δ] [Fintype R] [Fintype E] [Finite C] [Nonempty C]
  {z : Shape α D V δ R → K} {mask : D → α} {out : E → δ}
  {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}

omit [Finite V] [Finite C] [Nonempty C] in
private theorem cap (s : Scene) (hb : Block z mask out e p idx) :
    P.val (carrierLayout s.A s.L s.M s.T α D E δ) (carrier mask out e) ≤
      ↑(fee s.A s.L s.M s.T α D δ) := by
  let y : Shape α D E δ Unit → K :=
    fun a => if a.1.1 = mask a.1.2.1 ∧ a.1.2.2.2 = out a.1.2.2.1 then
       e a.1.2.2.1 a.1.2.1 else 0
  have hc : Copied y mask := by
    intro a x w b i hy
    contrapose! hy
    simp [y, hy]
  have hb' : Block y mask out e (1 : Matrix Unit Unit K) (fun w _ => w) := by
    refine ⟨?_, hb.bal_in, hb.bal_out, hb.card_eq, hb.full_transport, 1, by ext i j; simp [Matrix.mul_apply]⟩
    rintro a x w ⟨⟩ b ⟨⟩
    simp [y]
  have h := (extract P s.A s.L s.M s.T hb').trans
    (upper P s.A s.L s.M s.T y mask hc)
  simpa [benchmark] using h

private theorem tangent {x y c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → (1+a)*x ≤ a*y + (x + a^2*c)) :
    x ≤ y := by
  by_contra! hxy
  let a := min 1 ((x-y)/(c+1))
  have ha : 0 < a := lt_min (by norm_num) (by exact div_pos (by linarith) (by linarith))
  have hle : a*(c+1) ≤ x-y := (le_div_iff₀ (by linarith : 0 < c+1)).mp (min_le_right _ _)
  have hc' : a*c < x-y := by linarith
  linarith only [mul_lt_mul_of_pos_left hc' ha, h a ha (min_le_left _ _)]


private def reflected (s : Scene) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : Scene :=
  ⟨s.g, -(a*s.t), s.gone, by
    constructor <;> nlinarith only [ha1, mul_le_mul_of_nonneg_left s.th.2 ha.le,
      mul_le_mul_of_nonneg_left s.th.1 ha.le]⟩

omit [Nonempty α] [Nonempty D] [Nonempty δ] in
private theorem interpolate (s : Scene) (W : α × D × E × δ → K)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (1+a) * P.real (carrierLayout s.A s.L0 s.M0 s.T α D E δ) W ≤
      a * P.real (carrierLayout s.A s.L s.M s.T α D E δ) W +
      P.real (carrierLayout s.A (reflected s a ha ha1).L
        (reflected s a ha ha1).M s.T α D E δ) W := by
  let u := reflected s a ha ha1
  let b := a/(1+a)
  let c := 1/(1+a)
  have hc : b+c=1 := by unfold b c; field_simp; ring
  have hd : b-c*a=0 := by unfold b c; ring
  have h := (P.convexOn_real (carrierLayout (0 : Fin 4) 1 2 3 α D E δ) W).2
    (Set.mem_univ ![s.A, s.L, s.M, s.T]) (Set.mem_univ ![s.A, u.L, u.M, s.T])
    (show 0 ≤ b from by unfold b; positivity) (show 0 ≤ c from by unfold c; positivity) hc
  have hid (x : Plane) : b • x + c • x = x := by rw [← add_smul, hc, one_smul]
  have hl : b • s.L + c • u.L = s.L0 := by
    ext i
    fin_cases i <;> simp [Scene.L, Scene.pt, Scene.L0, u, reflected]
    linear_combination s.t * hd
  have hm : b • s.M + c • u.M = s.M0 := by
    ext i
    fin_cases i <;> simp [Scene.M, Scene.pt, Scene.M0, u, reflected, hc]
    linear_combination s.t * hd
  simp [-one_div, carrierLayout, Layout.map_prod, Layout.map_atom, hid, hl, hm] at h
  have hh := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1+a)
  have he : (1+a)*b = a := by unfold b; field_simp
  have hf : (1+a)*c = 1 := by unfold c; field_simp
  rw [mul_add, ← mul_assoc, ← mul_assoc, he, hf, one_mul] at hh
  exact hh

private theorem fee_near (s : Scene) (α D δ : Type)
    [Finite α] [Nonempty α] [Finite δ] [Nonempty δ]
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    let u := reflected s a ha ha1
    fee s.A u.L u.M s.T α D δ ≤ fee s.A s.L0 s.M0 s.T α D δ +
      a^2*((s.t^2/2)*(Real.log (Nat.card α)+Real.log (Nat.card δ))) := by
  intro u
  have ha' : 0 ≤ Real.log (Nat.card α) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  have hd' : 0 ≤ Real.log (Nat.card δ) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  have h₁ : dist s.A u.L - 1 ≤ (a*s.t)^2/2 := by
    simpa [u,reflected,Scene.A] using u.al.2
  have h₂ : dist u.M s.T - s.g ≤ (a*s.t)^2/2 := by
    have hh := (le_mul_of_one_le_right u.mt.1 u.gone).trans u.mt'
    simpa [u,reflected,Scene.T] using hh
  have h₃ : dist s.L0 s.M0 = 1 := s.flat.dist_LM
  unfold fee
  rw [s.dist_AL0,s.dist_M0T,h₃,u.dist_LM]
  linarith only [mul_le_mul_of_nonneg_right h₁ ha', mul_le_mul_of_nonneg_right h₂ hd']

/-- The lower bound charges the straight-line fee and the full column
wire at its true length, without an extra reflected fee or row charge. -/
public theorem lower (s : Scene) (hb : Block z mask out e p idx) :
    ↑(fee s.A s.L0 s.M0 s.T α D δ + dist s.M s.T * Real.log (Nat.card C)) ≤
      P.val (layout s.A s.L s.M s.T α D V δ R) z := by
  have hp : dist s.A s.T = dist s.A s.L0 + dist s.L0 s.M0 + dist s.M0 s.T := by
    have hl : dist s.L0 s.M0 = 1 := s.flat.dist_LM
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, hl]
    ring
  have hf := StackBound.flat P s.A s.L0 s.M0 s.T hp hb.bal_in hb.bal_out hb.card_eq hb.full_transport
  have hn : carrier mask out e ≠ 0 := by
    intro he
    rw [he, P.val_zero] at hf
    exact WithBot.coe_ne_bot (bot_unique hf)
  rw [P.val_eq_real _ hn, WithBot.coe_le_coe] at hf
  refine le_trans ?_ (extract P s.A s.L s.M s.T hb)
  rw [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe]
  apply add_le_add_left
  have ha' : 0 ≤ Real.log (Nat.card α) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  have hd' : 0 ≤ Real.log (Nat.card δ) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  refine tangent (c := (s.t^2/2)*(Real.log (Nat.card α)+Real.log (Nat.card δ)))
    (by positivity) ?_
  intro a ha h1
  let u := reflected s a ha h1
  have hh := (cap P u hb).trans (WithBot.coe_le_coe.mpr (fee_near s α D δ a ha h1))
  rw [P.val_eq_real _ hn, WithBot.coe_le_coe] at hh
  exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1+a)).trans
    ((interpolate P s (carrier mask out e) a ha h1).trans (add_le_add le_rfl hh))

#print axioms lower

end ABCHeight.Tangent
