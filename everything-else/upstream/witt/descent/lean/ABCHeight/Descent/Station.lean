import ABCHeight.Descent.Reindex
import ABCHeight.Descent.Stage

/-!
# One complete extraction step at arbitrary index
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

def powers (i : ℕ) : ℕ → ℕ := (2*i+2+·)

lemma powers_zero : powers 0 = (2+·) := by funext; simp [powers]

lemma powers_next (i : ℕ) : powers (i+1) = powers i ∘ (2+·) := by
  funext j
  simp only [powers,Function.comp_apply]
  omega

variable {F : Type*} [Field F]

structure Station (s : Finset F) (D : F → ℝ) (r i : ℕ) where
  P : ZP ℕ F
  L : ℝ
  S : ℝ
  nonzero : P ≠ 0
  energy : Energy (powers i) L P
  strong : Strong (mass P) P
  range : InRange (powers i) ((r:ℝ)+2) P
  tags : ∀ c ∈ s, Tag (mass P) (D c - S) (translate (powers i) c P)

variable {s : Finset F} {D : F → ℝ} {r i : ℕ}

def Progress (U : Station s D r i) (V : Station s D r (i+1)) : Prop :=
  U.S ≤ V.S ∧ mass V.P + width (powers i) U.P ≤ mass U.P ∧
  ∀ p Z v, LabelMixture s D p Z v →
    U.L - V.L + 2*mass V.P ≤ Z - v * U.S +
      (((r:ℝ)+2)*p-2)*width (powers i) U.P + ((r:ℝ)+2)*(1-p)*(V.S-U.S)

lemma Station.exists_next (hz : 0 ∈ s) (U : Station s D r i) :
    ∃ V : Station s D r (i+1), Progress U V := by
  let A := family (peak (powers i) (pack U.P))
  let b := rootMultiplicity 0 A
  let n := rootMultiplicity (MvPolynomial.C X) A
  obtain ⟨Q,T,hq,hne,ht,h0⟩ :=
    descent (pack_ne U.nonzero) (2*i+2) (X_ne_zero (R:=F))
  change A = X^b*(X-C (MvPolynomial.C X))^n*Q at hq
  have he : family (layer (powers i) (width (powers i) U.P) U.P) =
      X^b*(X-C (MvPolynomial.C X))^n*Q := hq
  have hi : Function.Injective (2+· : ℕ → ℕ) := fun _ _ h => Nat.add_left_cancel h
  have h0' : Q.coeff 0 ≠ 0 := by
    rw [h0]
    exact (map_ne_zero_iff _ (MvPolynomial.rename_injective _ hi)).mpr ht
  have hm := reindex_mass hi h0.symm
  have hnt : unpack T ≠ 0 := fun h => ht ((pack_unpack T).symm.trans (by rw [h,map_zero]))
  have hE : Energy (powers (i+1)) (U.L-b-n) (unpack T) := by
    rw [powers_next]
    exact Cap.reindex (W:=fun j => -(powers i j:ℝ)) hi h0.symm (transport_energy he U.energy)
  have hS : Strong (mass (unpack T)) (unpack T) := by
    rw [hm]
    exact Strong.reindex hi h0.symm (transport_strong he U.strong h0')
  have hR : InRange (powers (i+1)) ((r:ℝ)+2) (unpack T) := by
    rw [range_iff,powers_next]
    exact Cap.reindex (W:=outside (powers i) r) hi h0.symm
      (range_iff.mp (transport_range he U.range))
  have hT : ∀ c ∈ s, Tag (mass (unpack T)) (D c-(U.S+n))
      (translate (powers (i+1)) c (unpack T)) := by
    intro c hc
    rw [powers_next,hm]
    exact Tag.reindex hi h0.symm (transport_tag he (U.tags c hc) h0')
  refine ⟨⟨unpack T,U.L-b-n,U.S+n,hnt,hE,hS,hR,hT⟩,?_⟩
  dsimp only [Progress]
  rw [hm]
  refine ⟨le_add_of_nonneg_right (by positivity),transport_mass he h0',?_⟩
  intro p Z v hp
  have hh := single_stage (w:=powers i) (P:=U.P) (fun _ _ h => Nat.add_left_cancel h)
    hq h0' hne U.strong U.range hz U.tags (fun c _ => U.range.translate_all c) hp
  linarith only [hh]

end ABCHeight.Descent.Tangent
