module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Fold.Encoding
public import FilSpec
import DigitTransport.Fold.SmallMasks
import DigitTransport.Bounds
import FilHermiteMain
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section
open ABCHeight.Filiform (Tiny reduce red_reduce red_mul red_simple red_center)

namespace OAI.NumberTheory.ABC.DigitTransport.Fold.Pad
open OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder
open Hermite Real
open ABCHeight.Filiform.Hermite (Fits choose_parameters)

variable {p : Params} {P : PacketSys (ABCHeight.Filiform.Mask p.s)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

/-- Height allowance for one elementary move in the original scenario. -/
def cost (m ν : ℕ) (t : ℤ) : ℝ := 10 * m * ν * log (2 + m + |(t : ℝ)|)

/-- Use the original shift and its least residues. -/
def shift (t : ℤ) : p.Label → ℤ
  | none => t
  | some ℓ => t % (ℓ.val ^ p.s : ℕ)

/-- Cost and node bound for folded moves. In the product of the node
and multiplicity bounds one power of `σ` cancels. -/
structure Affordable (p : Params) (m ν : ℕ) : Prop where
  small : (m : ℝ) ≤ exp (p.X ^ 2)
  budget (t : ℤ) (ℓ : p.primes) : cost m ν (shift t (some ℓ)) ≤ p.q * p.X ^ 570

lemma affordable (hσ : 1 / p.X ^ 510 ≤ σ) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2)
    (hν : (ν : ℝ) ≤ σ * p.q) : Affordable p m ν := by
  have sx := p.s_le_k.trans p.k_le_X
  have small : (m : ℝ) ≤ exp (p.X ^ 2) := by scl only [sx, p.s_lo, hσ, hm]
  refine ⟨small, fun t ℓ => ?_⟩
  have sh : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
  scl unfold [cost] only [sx, p.s_lo, hσ, hm, hν, sh]

lemma shift_zero (i : p.Label) : shift 0 i = 0 := by cases i <;> simp [shift]

lemma shift_red (t : ℤ) (ℓ : p.primes) :
    (shift t (some ℓ) : ZMod ℓ) = t := by
  -- reducing mod ℓ^s preserves mod ℓ
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
  exact dvd_trans (b := ((ℓ.val ^ p.s : ℕ) : ℤ))
    (by exact_mod_cast dvd_pow_self ℓ.val (NeZero.ne p.s))
    (by unfold shift; exact Int.dvd_self_sub_emod ..)

/-- Representatives of masks at one node. -/
def node (g : ABCHeight.Filiform.Mask p.s) (k : Fin p.s) (t : ℤ) (j : Hermite.Slot m ν) (i : p.Label) :
    ABCHeight.Filiform.Mask p.s :=
  rep g i * ABCHeight.Filiform.simple k (shift t i + j.1.val)

lemma fits_node (A : Affordable p m ν) (g : ABCHeight.Filiform.Mask p.s) (k : Fin p.s) (t : ℤ) (j : Hermite.Slot m ν) :
    FitsLabel (node g k t j) := by
  intro ℓ
  refine ⟨?_, ?_⟩
  · unfold node
    have hj : (j.1.val : ℝ) ≤ exp (p.X ^ 2) :=
      (Nat.cast_le.mpr j.1.isLt.le).trans A.small
    have ht : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
    have sx := p.s_le_k.trans p.k_le_X
    have bound : |((shift t (some ℓ) + (j.1.val : ℤ) : ℤ) : ℝ)| ≤ exp (p.X ^ 3) := by
      push_cast
      refine (abs_add_le ..).trans ?_
      scl only [hj, ht, sx, p.s_lo]
    refine ((p.tiny_reduce ℓ g).mul (Tiny.simple k bound) (pow_nonneg p.X_pos.le _) (pow_nonneg p.X_pos.le _)).mono ?_
    scl only [sx, p.s_lo]
  · apply red_mul (p.prime ℓ) (p.s_lt_prime ℓ).le (red_reduce _ _)
    apply red_simple
    simp only [shift,Int.cast_add,ZMod.intCast_mod]

variable (b : Pad p P L) (str : P.MaskStrong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A

local notation "baseLeak" => 10 * (p.s : ℝ) ^ 3 * σ / p.σ.a
local notation "totalLeak" => baseLeak + 1 / p.X ^ 40
local notation "moveCost(" t ")" => labelCost (cost m ν t) (p.q * p.X ^ 600)

/-- Hermite matrix in each scenario, congruent to the original because determined mod
`ℓ` by the shift mod `ℓ`. This already gives the required transport between the
lists defined with the `node` representatives. -/
lemma raw (g : ABCHeight.Filiform.Mask p.s) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (j : Hermite.Slot m ν) => node g k 0 j i)
      (fun i j => node g k t j i)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) baseLeak := by
  refine ⟨fun i => matrix (shift t i), fun i => ?_, fun ℓ => ?_⟩
  · simp only [node, shift_zero, zero_add]
    refine (fit.good P str k (rep g i) _).mono ?_ le_rfl
    cases i with
    | none => exact le_rfl
    | some ℓ => exact A.budget t ℓ
  · simp only [red, matrix_map]
    simp only [Int.coe_castRingHom, shift_red]
    rfl

set_option maxHeartbeats 600000 in
/-- Insert pad, repair to the canonical representatives at both ends. -/
lemma padded (g : ABCHeight.Filiform.Mask p.s) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (jb : Hermite.Slot m ν × b.I) => b.enc i (node g k 0 jb.1 none) jb.2)
      (fun i jb => b.enc i (node g k t jb.1 none) jb.2)
      moveCost(t) totalLeak := by
  let dst (t : ℤ) (i : p.Label) (jb : Hermite.Slot m ν × b.I) := b.mask jb.2 * node g k t jb.1 i
  have along : FamilyTrip P Subtype.val (dst 0) (dst t)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) baseLeak :=
    .batch_right fun v =>
      (raw str fit A g k t).leftTranslate (fun _ => b.mask v)
  refine FamilyTrip.mono
    (.trans (.batch fun j => b.of_enc (fits_node A g k 0 j))
      (along.trans (.batch fun j => b.to_enc (fits_node A g k t j))))
    ?_ ?_
  · rintro (_ | ℓ)
    · simp
    · simp only [Pi.add_apply, labelCost_some]
      scl only [p.s_lo, p.s_le_k.trans p.k_le_X]
  · -- Include the leakage from both repairs.
    rw [add_left_comm]
    gcongr
    scl only [p.s_lo, p.s_le_k.trans p.k_le_X]

lemma move (k : Fin p.s) (g : ABCHeight.Filiform.Mask p.s) (t : ℤ) :
    b.routing.ride
      (fun j : Hermite.Slot m ν => g * ABCHeight.Filiform.simple k (j.1.val : ℤ))
      (fun j => g * ABCHeight.Filiform.simple k (t + j.1.val))
      moveCost(t) totalLeak := by
  have hx := p.X_pos
  refine ⟨Ride.mono ⟨⟨_, fit.good P str k g t⟩, ⟨matrix (-t), ?_⟩⟩
    le_rfl (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · simpa only [mul_assoc, ← ABCHeight.Filiform.simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
      using fit.good P str k (g * ABCHeight.Filiform.simple k t) (-t)
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, mul_assoc]
      using padded b str fit A (u * g) k t
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, cost, mul_assoc, ← ABCHeight.Filiform.simple_add,
      add_neg_cancel_left, Int.cast_neg, abs_neg]
      using padded b str fit A (u * g * ABCHeight.Filiform.simple k t) k (-t)

omit fit A

/-- Padded routing permits the elementary moves. -/
public theorem canMove : CanMove p b.routing := by
  intro σ hσ hσ'
  have hs : 2 ≤ p.s := by exact_mod_cast (le_trans (by norm_num) p.s_lo : (2 : ℝ) ≤ p.s)
  have ha : 0 < p.σ.a ∧ p.σ.a ≤ 1 / 4 := by
    change 0 < 1 / (2000000 * (p.s : ℝ) ^ 2) ∧ 1 / (2000000 * (p.s : ℝ) ^ 2) ≤ 1 / 4
    constructor <;> scl only [p.s_lo]
  have hq : (p.s : ℝ) ^ 3 ≤ σ * p.q := by
    scl only [p.q_lo, p.H_eq, p.s_lo, p.s_le_k.trans p.k_le_X, hσ]
  have hσ₀ := lt_of_lt_of_le (one_div_pos.mpr (pow_pos p.X_pos _)) hσ
  obtain ⟨m, ν, mp, νp, hm, fit⟩ := choose_parameters hs ha.1 ha.2 hσ₀ hσ' hq
  exact ⟨m, ν, mp, νp, hm, fit.many, b.move str fit (affordable hσ hm fit.many)⟩

end OAI.NumberTheory.ABC.DigitTransport.Fold.Pad
