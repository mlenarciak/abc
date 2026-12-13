module

public import DigitTransport.Cost.SlantedMask
public import OAI.NumberTheory.ABC.Cost.RestoreRoute
public import OAI.NumberTheory.ABC.Cost.Scene
public import OAI.NumberTheory.ABC.Cost.UpperDefs
import OAI.NumberTheory.ABC.Cost.UpperBasic

/-!
# Restoring the complementary mask and pricing the entire sum

The mask sent in the tilted packet has one coordinate for each active
channel. Supply the other coordinates by a direct wire. Its logarithmic
cost is the difference of the full and active mask logarithms.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Supported

open OAI.NumberTheory.Transcendence.Tensor
open Restore (quad)
open Real (log)
open Fintype (card)
open scoped Classical

variable {F I Y V B X C : Type} [Field F] {n : ℕ}

private theorem glue (J : Finset (Fin n)) (e f : Fin n → C) :
    (fun j : J => e j.val) = (fun j : J => f j.val) →
    (fun j : ↥(Jᶜ : Finset (Fin n)) => e j.val) =
      (fun j : ↥(Jᶜ : Finset (Fin n)) => f j.val) → e = f := by
  intro a b
  funext j
  by_cases hj : j ∈ J
  · exact congrFun a ⟨j,hj⟩
  · exact congrFun b ⟨j,Finset.mem_compl.mpr hj⟩

private theorem card_split [Fintype C] (J : Finset (Fin n)) :
    log (card (J → C)) + log (Nat.card (↥(Jᶜ : Finset (Fin n)) → C)) =
      log (card (Fin n → C)) := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow, ← add_mul, ← Nat.cast_add, Finset.card_add_card_compl]

variable [Fintype B] [Fintype X] [Fintype I] [Fintype Y] [Fintype V] [Fintype C]

public theorem restore {s : Scene} (R : UpperPrice F) (J : Finset (Fin n))
    (l : Y → Fin n → C) (U : B × X × (I × Y) × V → F) {p q : ℝ}
    (h : R.Cheap (quad s.A s.L s.M s.T B X (I × Y) (V × (J → C)))
        (tagged (fun y j => l y j.val) U) (p + dist s.M s.T * log (card (J → C)) - q)) :
    R.Cheap (quad s.A s.L s.M s.T B X (I × Y) (V × (Fin n → C))) (tagged l U)
      (p + dist s.M s.T * log (card (Fin n → C)) - q) := by
  let K := (Jᶜ : Finset (Fin n))
  let r : (Fin n → C) → K → C := fun e j => e j.val
  refine R.mono' ((R.tmul' h (R.wire s.M s.T (K → C))).of_pull
    (fun (b, x, (i, y), v, e) =>
      ((b, x, (i, y), v, fun j : J => e j.val), r (l y), r e)) ?_ ?_) ?_
  · rintro _ _ _ ⟨hb, hx, hi, he⟩
    exact ⟨⟨hb, hx, hi, fun a => congrArg
      (fun z : V × (Fin n → C) => (z.1, fun j : J => z.2 j.val)) (he a)⟩,
      fun a => congrArg (fun z : I × Y => r (l z.2)) (hi a),
      fun a => congrArg (fun z : V × (Fin n → C) => r z.2) (he a)⟩
  · rintro ⟨b, x, ⟨i, y⟩, v, e⟩
    simp only [tmul_apply, tagged, wire]
    by_cases he : e = l y
    · simp [he]
    rw [ite_eq_right he]
    by_cases h : r (l y) = r e
    · have hJ : (fun j : J => e j.val) ≠ fun j : J => l y j.val :=
        fun he' => he (glue J e (l y) he' h.symm)
      rw [ite_eq_right hJ, zero_mul]
    · rw [ite_eq_right h, mul_zero]
  · rw [← card_split J (C := C)]
    exact le_of_eq (by unfold K; ring)

end OAI.NumberTheory.ABC.Cost.Supported
