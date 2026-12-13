module
public import MixedLayers

public import Mathlib.Order.Filter.Finite
/-! Simultaneous potentials on every low layer of a shared row cap. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed.Row
open Finset Filter MvPolynomial OAI.NumberTheory.ABC.Polar
variable {I J C K : Type} [Fintype I] [Fintype C] [Fintype J] [Field K]
local notation "V" => Vec (I × C) K
local notation "W" => (J × C → V)

def closed (A : I → J → ℤ) (r d : ℕ) (y : W) : Prop :=
  (∀ a, Layer (safe r) (fun _ => 1) 1 d (y a)) ∧ CurlFree (forms A) y

theorem square_potential [Finite K] (A : I → J → ℤ) (r d : ℕ)
    (hi : Function.Injective (square A C r d K))
    (y : W) (hy : ∀ a, Layer (safe r) (fun _ => 1) 1 d (y a))
    (hc : CurlFree (forms A) y) :
    ∃ v, Layer (safe r) (fun _ => 1) 0 d v ∧ ∀ a, act (forms A a) v = y a := by
  let S := {z : W // closed A r d z}
  let cuts (z : S) := cut r d z.val
  have inv (z : S) : ins r d (cuts z) = z.val :=
    ins_cut r d _ fun a m hn => mem_slice.mpr (z.property.1 a m hn)
  have hc' : Function.Injective cuts := fun z z' e => Subtype.ext <| by
    rw [← inv z, ← inv z', e]
  let : Finite S := Finite.of_injective cuts hc'
  have step (z : S) : closed A r d (lap A r z.val) := by
    rw [lap_closed A r z.property.2]
    refine ⟨?_, fun a b => act_comm ..⟩
    intro a
    simpa only [add_zero] using
      (div_layer A z.val z.property.1).act (lower r) (forms_hom K A a)
  let T (z : S) : S := ⟨lap A r z.val, step z⟩
  have ci : Function.Injective T := by
    intro z z' h
    apply hc'
    apply hi
    change cut r d (lap A r (ins r d (cuts z))) = cut r d (lap A r (ins r d (cuts z')))
    rw [inv, inv]
    exact congrArg cuts h
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective ci (⟨y,hy,hc⟩ : S)
  refine ⟨divg A r z.val, div_layer A z.val z.property.1, ?_⟩
  have he : lap A r z.val = y := congrArg Subtype.val hz
  rw [lap_closed A r z.property.2] at he
  exact congrFun he

theorem large_potentials [Nonempty I] {A : I → J → ℤ} {r D : ℕ}
    (hA : Moments A) (hr : 0 < r) (hd : 100 * D ≤ Fintype.card I * r) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Potentials (safe r) (fun _ => 1) (fun _ => 1)
        (forms A : J × C → Poly (I × C) (ZMod p)) D := by
  have hh : ∀ᶠ p : ℕ in atTop, ∀ d : Fin (D+1), ∀ [Fact p.Prime],
      Function.Injective (square A C r d (ZMod p)) := by
    rw [Filter.eventually_all]
    exact fun d => square_large hA hr (by omega)
  filter_upwards [hh] with p hp
  intro _ d hd' y hy hc
  exact square_potential A r d (hp ⟨d,Nat.lt_succ_of_le hd'⟩) y hy hc

#print axioms large_potentials
end ABCHeight.Mixed.Row
