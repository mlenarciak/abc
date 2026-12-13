module

/- Adapted from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   The transfer construction is unchanged. The new argument also
   tracks the small degree after substituting at a packet center. -/

public import CappedJets
public import OAI.NumberTheory.ABC.Decoder.Transfer
import all OAI.NumberTheory.ABC.Decoder.Transfer
import OAI.NumberTheory.ABC.Witt.Ops

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.Capped

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar

variable {n p s q : ℕ} [Fact p.Prime] [NeZero s]

local notation "Out" => MvPolynomial (Fin n × Slot s) (ZMod p)
local notation "WC" => W p s (MvPolynomial (Slot s) (ZMod p))

/-- The mask cancels at every evaluation center. The translated output is a
Witt polynomial in the central slots alone, with channel degree unchanged. -/
private theorem combine_small (o : Orbit p s) (g : Fin n → G s ℤ)
    (θ : Fin n → WC) (y : Fin n → ℤ)
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = y i + centerVar p s)
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {e : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) e f) :
    Deg (ch p i) e
      (inBlocks (fun j => o.point (g j)) (waeval (combine θ) f)) := by
  let c (j : Fin n) : ℝ := if j = i then 1 else 0
  have H (j : Fin n) :
      WDeg (ch p i) (c j)
        (W.map (inBlocks (fun k => o.point (g k))) (combine θ j)) := by
    rw [combine_subst]
    simp only [combine, hθ, map_add, map_intCast]
    apply WDeg.add
    · rw [← map_intCast (W.map (p := p) (s := s)
        (C (σ := Fin n × Slot s) (R := ZMod p)))]
      exact WDeg.map_C.mono (by unfold c; split <;> norm_num)
    · intro l
      simp only [centerVar, W.slot_map, rename_X]
      apply Deg.X
      simp only [ch,c,smallWt,Slot.central]
      split <;> simp
  rw [algHom_waeval]
  refine hf.aeval ?_
  rintro ⟨j,l⟩
  simpa only [c,wt,ite_mul,one_mul,zero_mul] using H j l

variable {σ : Type} [Fintype σ] {D d : ℝ}

/-- The original ambient degree and jet estimate, plus the stronger
per-channel degree in the coordinate system of the translated residual. -/
theorem exists_transfer
    (o : Orbit p s) (mask : Fin n → G s ℤ)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (d * q * (p : ℝ)^(s-1)))
    (hd : d ≤ s) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] Out, T 1 = 1 ∧
      ∀ (z : σ → ℤ) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet (fun i => (z i : W p s (ZMod p))) r f 0 →
        Residual q d o (fun i => mask i * central s (∑ x, A i x * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ _ (waeval (combine θ) (pol.T f))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    apply (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono
    calc
      _ ≤ s * ((s : ℝ) * q * (p : ℝ)^(s-1)) := by gcongr
      _ = _ := by ring
  · refine combine_high _ _ θ (fun i => ∑ x, A i x * z x) (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)
  · intro i
    exact combine_small _ _ θ (fun j => ∑ x, A j x * z x) (fun j => hcenter j _) _ i (pol.deg f i)

end OAI.NumberTheory.ABC.Decoder.Capped
