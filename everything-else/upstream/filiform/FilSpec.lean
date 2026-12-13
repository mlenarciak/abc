module
public import ThinCappedDecoder
public import FilLetters

/- Adapted from OpenAI, openai/math 0a7d702, Decoder/PacketStrong.lean (Apache-2.0). -/

public import OAI.NumberTheory.ABC.Decoder.Packet
public import OAI.NumberTheory.ABC.Decoder.GroupDefs
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic

/-!
# Quantitative and interpolation predicates for packet families

Indexing by integral masks suffices. Along a simple-root line, any single
packet basis element at an integer node is the value of a low-degree
polynomial whose first few Taylor coefficients at all integer nodes lie
in prescribed (slightly larger) packets.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Decoder

open Polynomial ABCHeight.Filiform

structure Packet.MaskStrong {s p : ℕ} [NeZero s] [Fact p.Prime] (P : Packet (Mask s) p)
    (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (s : ℝ)^2 / a)^(s^2 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * s^2 * q * p^s + 1)^(s^3)
  line : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (s : ℝ)^3) → (s : ℝ)^3 ≤ σ * q →
    ∃ B : Mask s → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (s : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ (g : Mask s) (i : Fin s) (t : ℤ) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
          (∀ v, (w v).eval (t : ZMod p) = P.F (g * ABCHeight.Filiform.simple i t) v b) ∧
          ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (x : ZMod p) (w v)).coeff h) ∈ B (g * ABCHeight.Filiform.simple i x)

def PacketSys.MaskStrong {s : ℕ} [NeZero s] (P : PacketSys (Mask s))
    (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P p).MaskStrong a q


open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox

/-- The factor on the error fraction in the radius inequality is just
the degree supplied by the polarization theorem, measured in units q P. -/
def Packet.MaskRobust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (Mask s) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β u : ℝ},
    0 ≤ u → u ≤ s →
    Polarization A p s D (u * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * u) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * ABCHeight.Filiform.center s (∑ x, A j x * z i x)))

/-- Strong packet systems with robust decoding exist for `q ≥ s³`. -/
def MaskSpec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (Mask s),
        P.MaskStrong a q ∧ ∀ (p : ℕ) [Fact p.Prime], s ≤ p → (P p).MaskRobust a q


end OAI.NumberTheory.ABC.Decoder
