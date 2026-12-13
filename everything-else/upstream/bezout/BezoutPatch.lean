module

public import BezoutRecord
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement

@[expose] public section
noncomputable section

namespace ABCHeight.Shift.Setup
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes ABC.Effective.Rational MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-!
Store one extra integer in the reserved slot at direction two. The existing
three entries and the two auxiliary numbers ignore that slot.
-/

namespace Spare
variable {P : Param} {t : Triple} (r : Record P t) (y : P.Axis → ℤ) (w : ℤ)

def patch : P.Axis → ℤ := Function.update y (scalePos P) w

lemma patch_entry (i : Fin 3) :
    eval (patch y w) ((digitForm r.c).a i) = eval y ((digitForm r.c).a i) := by
  have hn : patch y w none = y none :=
    Function.update_of_ne (by simp [scalePos,place]) _ _
  have h (x : Fin P.E) (j : Fin (len r.c i x)) :
      patch y w (coord r.c i x j) = y (coord r.c i x j) :=
    Function.update_of_ne (away r i x j (2,onePos P)).symm _ _
  simp only [Form.a,map_prod,map_pow,eval_g,h,hn]

lemma patch_aux (i : Fin 3) (hi : i ≠ 2) :
    eval (patch y w) (aux P i) = eval y (aux P i) := by
  have hn : patch y w (basePos P) = y (basePos P) := by
    refine Function.update_of_ne ?_ _ _
    intro he
    have e := (all_places P) he
    have hh := congrArg (fun q : Slot P => q.2.val) e
    simp [onePos] at hh
  have h (j : Fin (P.k+1)) :
      patch y w (place P (i,j)) = y (place P (i,j)) := by
    refine Function.update_of_ne ?_ _ _
    exact fun he => hi (congrArg Prod.fst ((all_places P) he))
  simp only [aux,Digits.poly,map_sum,map_mul,map_pow,eval_X,h,hn]

def scalePoly (c : P.Code) : MvPolynomial P.Axis ℤ :=
  aux P 0 * (digitForm c).a 0 - aux P 1 * (digitForm c).a 1

lemma patch_poly :
    eval (patch y w) (scalePoly r.c) = eval y (scalePoly r.c) := by
  simp only [scalePoly,map_sub,map_mul,patch_entry r,patch_aux y w 0 (by decide),
    patch_aux y w 1 (by decide)]

lemma patch_label (hy : IsLabel (digitForm r.c) y) :
    IsLabel (digitForm r.c) (patch y w) := by
  simpa only [IsLabel,patch_entry r] using hy

lemma patch_cong {M : ℕ} (h : ∀ j, (y j : ZMod M) = r.z j)
    (hu : eval r.z (scalePoly r.c) = 1) (hl : r.z (scalePos P) = 1) :
    ∀ j, (patch y (eval y (scalePoly r.c)) j : ZMod M) = r.z j := by
  intro j
  by_cases hj : j = scalePos P
  · subst j
    rw [patch,Function.update_self,hl,ABC.Effective.Rational.eval_mod _ h,hu]
  rw [patch,Function.update_of_ne hj,h]

end Spare

end ABCHeight.Shift.Setup
