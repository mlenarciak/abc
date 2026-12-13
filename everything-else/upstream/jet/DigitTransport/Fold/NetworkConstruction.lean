module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Fold.Network
public import DigitTransport.Fold.BoxScales
import DigitSchedule
import MaskBudget
public import DigitTransport.Fold.Encoding
import DigitTransport.Fold.PaddedPath
import DigitTransport.Fold.SmallMasks
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Decoder.Group
import DigitTransport.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.ABC.DigitTransport.Fold
open OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

-- Costs as in `CanExpand`.
private def cost (p : Params) (A B : ℝ) : p.Label → ℝ :=
  labelCost (p.q * B * exp (A / 16 + (p.s : ℝ)^32)) (p.q * p.X ^ 610)

private def leak (p : Params) (A : ℝ) : ℝ :=
  2 * exp (-A / 16 + (p.s : ℝ)^32)

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

private abbrev Path (A B : ℝ) (d : ℕ) : Prop :=
  Routing.Shuttle b.routing (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
    (cost p A B) (leak p A) d

-- A leg out of the hub, given expansions to the pad and far scales.
private theorem leg {d : ℕ}
    (far : r.Path b r.hub r.far d)
    (pad : r.Path b r.hub r.pad d)
    {J : Type} [Fintype J] (hd : d ∣ Fintype.card J)
    (plus : J × b.I → Box p.s r.hub) (he : EvenFibers plus)
    (y : p.Label → ℤ)
    (hy : |(y none : ℝ)| ≤ exp (3 * p.H / p.k))
    (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ)) :
    FamilyTrip P Subtype.val (fun _ j => (plus j).val)
      (fun i j => (plus j).val * central p.s (y i))
      (fun i => p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B)) := by
  have tight := hub_bounds p.s_lo p.W_lo r.bounds.2.1 r.bounds.2.2.1 p.k_lo
  -- Central translation as a foldable path (out, match, back).
  have hy' : |(y none : ℝ)| ≤ exp (r.far / 2) :=
    hy.trans (exp_le_exp.mpr (by scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds]))
  have hf : (p.s : ℝ) ^ 4 ≤ r.far := by scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds]
  have hm := boxTheorems.match_central (by scl only [p.s_lo]) hf _ hy'
  have shift := (Routing.Shuttle.of_match b.routing hm).enlarge far.pos far.right
  have path := (far.trans_same shift).trans_same
    (far.symm.leftTranslate (central p.s (y none)))
  -- Wrapped up at the pads.
  obtain ⟨x, hx⟩ := EvenFibers.exists_of_dvd (path.left.trans hd)
  have ht (j : J) : Tiny p.X (x j).val :=
    p.tiny_box (by scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds]) (x j)
  have middle := b.wrap y small cong ht (path.ride hd hx hx)
  -- Add a trip to reach the pads and another to return in the translated frame.
  have hd' : d ∣ Fintype.card (J × b.I) := by
    rw [Fintype.card_prod]
    exact hd.trans (dvd_mul_right _ _)
  have plain := FoldRide.plain (pad.ride hd' he (b.even.comp EvenFibers.snd))
  simp_rw [← central_comm]
  refine (((FamilyTrip.of_trip plain.forward).trans middle).trans
    ((FamilyTrip.of_trip plain.backward).leftTranslate (fun i => central p.s (y i)))).mono ?_ ?_
  · -- cost, target and replacements
    intro i
    let h := p.σ.zeta * p.height i / (8 * p.σ.n)
    have budget :
        cost p r.hub r.far i ≤ h / 6 ∧
        cost p r.hub r.pad none ≤ h / 6 ∧ connectorCost p i ≤ h / 6 := by
      dsimp only [h]
      cases i <;>
        simp only [cost, connectorCost, labelCost_none, labelCost_some, Params.height, Scale.zeta] <;>
        scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds, tight.1]
    change _ ≤ h
    simp only [Pi.add_apply, Pi.zero_apply]
    linarith only [budget.1, budget.2.1, budget.2.2]
  · -- leakage
    let e := exp (-p.σ.kappa * p.σ.B)
    have h : leak p r.hub ≤ e / 7 ∧ exp (-r.far / (16 * p.s)) ≤ e / 7 ∧
        connectorLeak p ≤ e / 7 := by
      refine ⟨?_,?_⟩
      · have hk : p.σ.kappa * p.σ.B = 72000000000000000000000000000000 * (p.s : ℝ)^42 * p.W^6 * packetScale p.s := by
          unfold Scale.kappa Scale.B
          rw [show p.σ.S = (p.s:ℝ) from rfl,show p.σ.W = p.W from rfl]
          ring
        unfold e
        rw [neg_mul,hk]
        exact tight.2
      have he : 1 / (p.k : ℝ) ≤ e := by
        unfold e
        rw [neg_mul,exp_neg,one_div]
        apply (inv_le_inv₀ p.k_pos (exp_pos _)).mpr
        refine (exp_le_exp.mpr ?_).trans p.k_lo
        unfold Scale.kappa Scale.B
        rw [show p.σ.S = (p.s:ℝ) from rfl,show p.σ.W = p.W from rfl]
        linarith only [mul_nonneg (mul_nonneg (pow_nonneg p.s_pos.le 41) (pow_nonneg p.W_pos.le 6)) (packetScale_pos p.s).le]
      constructor
      · refine le_trans ?_ (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 7))
        rw [neg_div]
        scl only [p.bounds,packetScale_one p.s,packetScale_le p.s_lo,r.bounds]
      · refine le_trans ?_ (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 7))
        scl unfold [connectorLeak] only [p.bounds]
    change _ ≤ e
    linarith only [h.1, h.2.1, h.2.2]

-- Take the product of the three expansion lengths as a common multiple.
private theorem paths (expand : CanExpand p b.routing) :
    ∃ d : ℕ, log d ≤ p.X ^ 1200 ∧
      r.Path b r.start r.hub d ∧ r.Path b r.hub r.far d ∧ r.Path b r.hub r.pad d := by
  have grow {A B : ℝ} (grid : ∃ j, B = Expansion.level p.s A j)
      (bound : (p.s : ℝ) ^ 32 ≤ A ∧ A ≤ (p.s : ℝ) ^ 220 ∧ B ≤ p.X ^ 1000 ∧ 4 * (p.s:ℝ) * A ≤ B) :
      ∃ d : ℕ, log d ≤ p.X ^ 1100 ∧ r.Path b A B d := by
    obtain ⟨j, hj⟩ := grid
    exact expand _ _ _ bound.1 bound.2.1 hj bound.2.2.1 bound.2.2.2
  obtain ⟨d₁, k₁, p₁⟩ := grow r.grid_hub (by scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds])
  obtain ⟨d₂, k₂, p₂⟩ := grow r.grid_far (by scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds])
  obtain ⟨d₃, k₃, p₃⟩ := grow r.grid_pad (by scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds])
  have hd := mul_pos (mul_pos p₁.pos p₂.pos) p₃.pos
  refine ⟨d₁ * d₂ * d₃, ?_,
    p₁.enlarge hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    p₂.enlarge hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    p₃.enlarge hd (dvd_mul_left _ _)⟩
  scl only [p.bounds, k₁, k₂, k₃, p₁.pos, p₂.pos, p₃.pos]

/-- Construct the network, using any pad supporting expansion. -/
public theorem realize (expand : CanExpand p b.routing)
    (y : p.Label → Fin p.σ.n → ℤ)
    (hy : ∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k))
    (small : ∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) :
    Nonempty (Network p P y) := by
  classical
  obtain ⟨d, k, first, far, pad⟩ := r.paths b expand
  have : NeZero d := ⟨first.pos.ne'⟩
  -- Family trips use the full index type Fin d × b.I. Also
  -- can transport on just Fin d (for the wrapped middle).
  have hd : d ∣ Fintype.card (Fin d) := by simp
  have hd' : d ∣ Fintype.card (Fin d × b.I) := by simp
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd')
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd')
  obtain ⟨via, hv⟩ := (FoldRide.plain (first.ride hd' hm hp)).forward
  choose leg good red using fun j =>
    r.leg b far pad hd plus hp (fun i => y i j) (hy j) (fun ℓ => small ℓ j) (fun ℓ => cong ℓ j)
  have hs : 1000 ≤ p.s := by scl only [p.s_lo]
  refine ⟨{
    start := r.start
    hub := r.hub
    D := Fin d × b.I
    size := ?_
    size_minus := ?_
    size_plus := ?_
    minus := minus
    plus := plus
    minus_even := hm
    plus_even := hp
    via := via
    leg i j := leg j i
    via_good := ?_
    leg_good i j := good j i
    leg_cong ℓ j := red j ℓ }⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    have hI : 0 < Fintype.card b.I := Fintype.card_pos
    scl only [p.bounds, k, b.log_card, first.pos, hI]
  · refine (box_budget hs ?_).trans ?_
    · rw [r.bounds.1]
      scl only [p.s_lo,p.W_lo,p.W_hi,packetScale_one p.s]
    rw [r.bounds.1]
    change _ ≤ 16000000000000000000000000 * (p.s:ℝ)^38 * p.W^5 * packetScale p.s
    linarith only [mul_pos (mul_pos (pow_pos p.s_pos 38) (pow_pos p.W_pos 5)) (packetScale_pos p.s)]
  · refine (box_budget hs ?_).trans ?_
    · scl only [p.bounds, packetScale_one p.s, packetScale_le p.s_lo, r.bounds]
    change _ ≤ 13000000 * (p.s : ℝ)^7 * p.W * (16000000000000000000000000 * (p.s : ℝ)^38 * p.W^5 * packetScale p.s)
    linarith only [mul_le_mul_of_nonneg_left r.bounds.2.2.1 (pow_nonneg p.s_pos.le 3),
      mul_le_mul_of_nonneg_right p.s_lo (mul_nonneg (mul_nonneg (pow_nonneg p.s_pos.le 44) (pow_nonneg p.W_pos.le 6)) (packetScale_pos p.s).le),
      mul_nonneg (mul_nonneg (pow_nonneg p.s_pos.le 44) (pow_nonneg p.W_pos.le 6)) (packetScale_pos p.s).le]
  · intro i
    refine hv.mono ?_ ?_
    · have hh : r.hub ≤ (p.s : ℝ)^220 := by
        refine r.bounds.2.2.1.trans ?_
        scl only [p.s_lo,p.W_lo,p.W_hi,packetScale_one p.s,packetScale_le p.s_lo]
      have h₀ : 0 < r.hub := by
        refine lt_of_lt_of_le ?_ r.bounds.2.1
        have := p.s_pos
        have := p.W_pos
        have := packetScale_pos p.s
        positivity
      have ex : exp (r.start/16+(p.s:ℝ)^32) ≤ p.k := by
        rw [r.bounds.1]
        refine le_trans (exp_le_exp.mpr ?_) p.k_lo
        scl only [p.s_lo,p.W_lo,p.W_hi,packetScale_one p.s,packetScale_le p.s_lo]
      cases i with
      | none =>
        simp only [cost,labelCost_none,Params.height,Scale.zeta]
        refine le_trans (mul_le_mul_of_nonneg_left ex
          (mul_nonneg (Nat.cast_nonneg _) h₀.le)) ?_
        scl only [p.bounds,h₀,hh]
      | some ℓ =>
        simp only [cost,labelCost_none,Params.height,Scale.zeta]
        refine le_trans (mul_le_mul_of_nonneg_left ex
          (mul_nonneg (Nat.cast_nonneg _) h₀.le)) ?_
        scl only [p.bounds,h₀,hh]
    · have h2 : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
      unfold leak Scale.lam Scale.B
      rw [r.bounds.1,show p.σ.S = (p.s : ℝ) from rfl,show p.σ.W = p.W from rfl]
      refine le_trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) ?_
      rw [← exp_add, exp_le_exp]
      have hp := p.s_pos
      field_simp
      have h : (p.s:ℝ)^32 ≤ (p.s:ℝ)^35 * p.W^5 * packetScale p.s := by
        scl only [p.s_lo,p.W_lo,packetScale_one p.s]
      linarith only [h,one_le_pow₀ (n := 32) p.one_le_s]

end

end Plan
end OAI.NumberTheory.ABC.DigitTransport.Fold
