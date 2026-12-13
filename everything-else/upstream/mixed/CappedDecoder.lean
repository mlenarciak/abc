module

/- Adapted from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Derived from Decoder.Spec and Decoder.Robust, now with separate
   hypotheses on per-channel polarized degree and bad-channel count. -/

public import CappedTransfer
public import OAI.NumberTheory.ABC.Decoder.Robust
import all OAI.NumberTheory.ABC.Decoder.Robust
import OAI.NumberTheory.ABC.Decoder.OrbitProof
import OAI.NumberTheory.ABC.Decoder.PacketRealize

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

/-- The factor on the error fraction in the radius inequality is just
the degree supplied by the polarization theorem, measured in units q P. -/
def Packet.CapRobust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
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
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))

/-- Strong packet systems with robust decoding exist for `q ≥ s³`. -/
def CappedSpec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).CapRobust a q


namespace Capped
variable {Row Col : Type} [Fintype Row]
variable {s p n q : ℕ} [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → ℤ}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a u : ℝ}

local notation "Out" => MvPolynomial (Fin n × Slot s) (ZMod p)

/-- Product with a probe is the target constant matrix up to residuals. -/
private def Reads (q : ℕ) (u : ℝ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (F : Matrix Col Row Out) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ d e, Residual q u o g radius
    ((F * U.map (C (σ := Fin n × Slot s))) d e - C (Y d e))

private def centers (s : ℕ) [NeZero s] (A : Fin n → σ → ℤ) (z : L → σ → ℤ)
    (mask : Fin n → G s ℤ) (i : L) (j : Fin n) : G s ℤ :=
  mask j * central s (∑ x, A j x * z i x)

private theorem reads_certificate (hu : u ≤ s)
    (pol : Polarization A p s D (u * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (o : Orbit p s) (mask : Fin n → G s ℤ) :
    ∃ F : Matrix Col Row Out,
      (∀ i alt, Reads q u o (centers s A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q u o (centers s A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol hu
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun d r => (hdeg d r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt d e
    rw [← transfer_entry hT]
    refine ht (z i) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, sub_probe, Matrix.sub_apply, Jet, sub_zero]
    exact hdiff i alt d e
  · intro d e
    rw [← transfer_entry hT]
    refine ht (z target) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid d e

variable {o : Orbit p s}

theorem hasDecode_frame (hu0 : 0 ≤ u) (hu : u ≤ s)
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D (u * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * u) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p s q a)
      (fun i j mask => fr.frame (mask * central s (∑ x, A j x * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate hu pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hu0 hr (centers s A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hu0 hr _ F _ _ P J hJ hP hid


end Capped

variable {s p q : ℕ} [NeZero s] [Fact p.Prime] {a : ℝ} {o : Orbit p s}

/-- Robust decoding (§6), for packets coming from an orbit and frame. -/
theorem FrameData.capRobust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fr.packet.CapRobust a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 hu pol hcert hD hd _ hr
  exact Capped.hasDecode_frame hu0 hu fr ha ha' pol hcert hD hd hr

/-- Reduce decoder specification to orbit and frame realization. -/
theorem capped_spec_of_orbit_frame (ho : OrbitStatement) (hf : FrameStatement) : CappedSpec := by
  intro s _ hs a ha ha' q hq
  have both (p : ℕ) [Fact p.Prime] :
      ∃ P : Packet (G s ℤ) p, P.Strong a q ∧ P.CapRobust a q := by
    obtain ⟨o⟩ := ho p s
    obtain ⟨fr, hfr⟩ := hf p s o q a hs hq ha ha'
    exact ⟨fr.packet, hfr, fr.capRobust ha.le (ha'.trans (by norm_num))⟩
  choose P hP hd using both
  exact ⟨P, hP, hd⟩


/-- Same population, aspect and interpolation data as the original decoder. -/
theorem cappedDecoder : CappedSpec :=
  capped_spec_of_orbit_frame orbitStatement frame_realize

end OAI.NumberTheory.ABC.Decoder
