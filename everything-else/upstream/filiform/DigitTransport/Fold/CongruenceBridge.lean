module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Fold.Padding
public import FilSpec
import DigitTransport.Fold.SmallMasks
import FilRepairBridge
import DigitTransport.Bounds
import OAI.NumberTheory.ABC.Transport.BoxBoundary
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section
open ABCHeight.Filiform (Tiny reduce red_reduce red_mul red_simple red_center)

namespace OAI.NumberTheory.ABC.DigitTransport.Fold
open OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite
open ABCHeight.Filiform.Hermite (Fits choose_parameters)

/-! ## Batching and composition -/

section

variable {M I J : Type} [Fintype I] [Fintype J] {h e d : ℝ}

private lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

private lemma match_batch {x y : I × J → M}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) :
    Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j _ => hπ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

/-- Composing elementary repairs with additive costs. -/
private lemma word [Monoid M] {P : PacketSys M} {ℓ : ℕ}
    {S : Set M} {g : I → M} {z : M} {n : ℕ}
    (move : ∀ a ∈ S, Match g (fun i => g i * a) d ∧ IdTrip P ℓ g (fun i => g i * a) h e)
    (hz : z ∈ S ^ n) :
    IdTrip P ℓ g (fun i => g i * z) (n * h) (n * (e + 2 * d)) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    simpa [hz] using IdTrip.refl P ℓ g
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨m, trip⟩ := move a ha
    -- Transport the first letter and reindex the repair for the tail.
    simp only [← mul_assoc]
    refine (trip.trans (IdTrip.rematch (· * b) m.symm (ih hb))).mono ?_ ?_ <;>
      rw [Nat.cast_succ] <;> exact le_of_eq (by ring)

end

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

local notation "W" => p.X ^ 20  -- letter truncation, larger than masks being compared
local notation "ε" => 1 / p.X ^ 70  -- per-operation leakage or mismatch allowance
local notation "Idx" => ABCHeight.Filiform.Box p.s L × Hermite.Slot m ν

private lemma scales (hL : p.X ^ 100 ≤ L) : Scales p.s L (L / (8 * p.s)) :=
  Scales.of_ge (by scl only [p.s_lo]) (by scl only [p.bounds, hL])

private lemma stable (hL : p.X ^ 100 ≤ L) {z : ABCHeight.Filiform.Mask p.s} (hz : Tiny W z) :
    Match ABCHeight.Filiform.Box.val (fun i : ABCHeight.Filiform.Box p.s L => i.val * z) ε := by
  refine match_mono (hz.stable (by scl only [p.s_lo]) (by scl only [p.bounds,hL])
    (by scl only [p.bounds,hL])).symm ?_
  scl only [p.bounds,hL]

variable {P : PacketSys (ABCHeight.Filiform.Mask p.s)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL in
private lemma initial_match {x : ABCHeight.Filiform.Mask p.s} (hx : Tiny (p.X ^ 10) x) :
    Match (fun b : Idx => b.1.val) (fun b => b.1.val * x) ε :=
  match_batch fun _ => stable hL (hx.mono (pow_le_pow_right₀ p.one_le_X (by decide)))

include hL hm fit

private lemma card (hL' : L ≤ p.X ^ 101) (hm₀ : 0 < m) (hν₀ : 0 < ν) :
    log (Fintype.card Idx) ≤ p.X ^ 200 := by
  simp only [Hermite.Slot, Fintype.card_prod, Fintype.card_fin]
  scl only [p.bounds, hm, fit.many, hm₀, hν₀, ABCHeight.Filiform.Box.card_bound (scales hL), hL, hL',
    show 0 < Fintype.card (ABCHeight.Filiform.Box p.s L) from Fintype.card_pos]

variable (hP : P.MaskStrong p.σ.a p.q)
include hP

/-- Repair by one letter. -/
private lemma letter (ℓ : p.primes) :
    ∀ a ∈ ABCHeight.Filiform.letters p.s (ℓ.val : ℤ) W W,
      Match (fun b : Idx => b.1.val) (fun b => b.1.val * a) ε ∧
      IdTrip P ℓ (fun b : Idx => b.1.val) (fun b => b.1.val * a)
        (p.q * p.X ^ 150) (ε + 2 * ε) := by
  intro a ha
  obtain ⟨i,t,hd,ht,rfl⟩ := ABCHeight.Filiform.letter_simple (by scl only [p.s_lo]) ha
  rw [max_self] at ht
  refine ⟨match_batch (fun _ => stable hL (Tiny.simple i ht)), ?_⟩
  -- Insert the Hermite node offsets j and rematch simultaneously
  -- after the move, undoing this permutation.
  have offsets : Match (fun b : Idx => b.1.val)
      (fun b => b.1.val * ABCHeight.Filiform.simple i (b.2.1.val : ℤ)) ε := by
    refine match_batch fun j => ?_
    change Match ABCHeight.Filiform.Box.val (fun g : ABCHeight.Filiform.Box p.s L => g.val * ABCHeight.Filiform.simple i (j.1.val : ℤ)) ε
    refine stable hL (Tiny.simple i ?_)
    scl only [j.1.isLt, p.bounds, hm]
  refine IdTrip.rematch (· * ABCHeight.Filiform.simple i t) offsets (IdTrip.batch fun g => ?_)
  simp only [Function.comp_apply, mul_assoc, ← ABCHeight.Filiform.simple_add, add_comm _ t]
  refine (filiform_idTrip fit P hP i g.val t ℓ (p.prime ℓ) ?_ hd).mono ?_ ?_
  · scl only [p.bounds, hm, p.prime_lo ℓ]
  · scl only [p.bounds, hm, ht, fit.many, p.prime_hi ℓ]
  · scl unfold [Scale.a] only [p.bounds]

private lemma repair (ℓ : p.primes) {x y : ABCHeight.Filiform.Mask p.s} (hx : Tiny (p.X ^ 10) x)
    (hy : Tiny (p.X ^ 10) y) (hxy : ABCHeight.Filiform.red p.s ℓ x = ABCHeight.Filiform.red p.s ℓ y) :
    IdTrip P ℓ (fun b : Idx => b.1.val * x) (fun b => b.1.val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50) := by
  have hlen := ABCHeight.Filiform.length_le (s := p.s) (by scl only [p.s_lo])
  have small : Tiny (p.X^12) (x⁻¹ * y) :=
    (hx.pair hy (pow_nonneg p.X_pos.le _)).mono (by scl only [p.bounds])
  have t := word (letter hL hm fit hP ℓ)
    (small.word (p.prime ℓ) (p.s_lt_prime ℓ) hxy (pow_nonneg p.X_pos.le _)
      (by scl only [p.bounds,p.prime_hi ℓ])
      (by unfold ABCHeight.Filiform.repairMax ABCHeight.Filiform.repairUnit; scl only [p.bounds]))
  have r := IdTrip.rematch (· * (x⁻¹ * y)) (initial_match hL hx).symm t
  simp only [Function.comp_def, mul_assoc, mul_inv_cancel_left] at r
  refine r.mono ?_ ?_ <;> scl only [p.bounds, hlen]

end

/-- Existence of a padding list supporting repairs that leave no trace
modulo the auxiliary prime. The list repeats the box at scale `L`, which
can be chosen to lie on the expansion grid. -/
public theorem exists_pad (p : Params) (P : PacketSys (ABCHeight.Filiform.Mask p.s))
    (hP : P.MaskStrong p.σ.a p.q) {L : ℝ} (hL : p.X ^ 100 ≤ L) (hL' : L ≤ p.X ^ 101) :
    Nonempty (Pad p P L) := by
  let σ := 1 / p.X ^ 80
  obtain ⟨m, ν, hm₀, hν₀, hm, fit⟩ : ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2 ∧ Fits p.s p.σ.a σ p.q m ν := by
    apply choose_parameters <;> scl unfold [Scale.a, σ] only [p.bounds]
  have : NeZero m := ⟨hm₀.ne'⟩
  have : NeZero ν := ⟨hν₀.ne'⟩
  exact ⟨{
    I := ABCHeight.Filiform.Box p.s L × Hermite.Slot m ν
    box := Prod.fst
    even := EvenFibers.fst
    log_card := card hL hm fit hL' hm₀ hν₀
    match_small hx := match_mono (initial_match hL hx) (by scl only [p.bounds])
    repair ℓ := repair hL hm fit hP ℓ
  }⟩

end OAI.NumberTheory.ABC.DigitTransport.Fold
