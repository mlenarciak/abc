module

public import ShiftScale
import all OAI.NumberTheory.ABC.Rational.ProbesArch
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace ABCHeight.Shift.Setup
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes ABC.Effective.Rational MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-!
Unused digit coordinates. Any record has fewer than half of the digit
coordinates occupied in rows eight and nine. Pairing these two rows
leaves room for an additional full string in each direction.
-/

namespace Spare
variable {P : Param} {t : Triple} (r : Record P t)

lemma room (i : Fin 3) (x : Fin P.E) (hi : 7 ≤ x.val) :
    4 * len r.c i x ≤ P.k := by
  have hb : (digitForm r.c).K ≤ 2 * P.k := by
    have hh := r.cost_global
    rw [← k_step P t] at hh
    have he := mul_le_of_le_one_left (show 0 ≤ (P.k : ℝ) * step P t from
      mul_nonneg (Nat.cast_nonneg _) (step_pos P t).le) (P.ele.trans (by norm_num))
    have hr : ((digitForm r.c).K : ℝ) * step P t ≤ 2 * P.k * step P t := by
      linarith only [hh,he]
    exact_mod_cast (le_of_mul_le_mul_right hr (step_pos P t))
  have hs : powIdx x * len r.c i x ≤ (digitForm r.c).k i :=
    Finset.single_le_sum (f := fun x => powIdx x * len r.c i x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have he : 8 * len r.c i x ≤ 2 * P.k :=
    (Nat.mul_le_mul_right _ (show 8 ≤ powIdx x from Nat.succ_le_succ hi)).trans
      (hs.trans (((digitForm r.c).k_le i).trans hb))
  omega

lemma many (P : Param) : 9 ≤ P.E := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil (3 / P.eps))
  rw [le_div_iff₀ P.epos, Nat.cast_ofNat]
  linarith only [P.ele]

abbrev Slot (P : Param) := Fin 3 × Fin (P.k+1)

def place (P : Param) (q : Slot P) : P.Axis :=
  some (q.1, ⟨7 + q.2.val % 2, by have := many P; omega⟩,
    ⟨P.k - q.2.val / 2, by omega⟩)

lemma all_places (P : Param) : Function.Injective (place P) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  simp only [place, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext he.1 (Fin.ext (by dsimp; omega))

lemma away (i : Fin 3) (x : Fin P.E) (j : Fin (len r.c i x)) (q : Slot P) :
    place P q ≠ coord r.c i x j := by
  intro he
  simp only [place, coord, Option.some.injEq, Prod.mk.injEq] at he
  have he₁ := congrArg Fin.val he.2.1
  have he₂ := congrArg Fin.val he.2.2
  simp only [Fin.val_castLE] at he₁ he₂
  have hr := room r i x (by omega)
  omega

lemma free (v : Slot P → ℤ) (i : Fin 3) (x : Fin P.E) :
    eval (Function.extend (place P) v r.z) ((digitForm r.c).g i x) = (r.factor i).g x := by
  rw [← r.eval_g i x, eval_g, eval_g]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.extend_apply' _ _ _ (by rintro ⟨q,hq⟩; exact away r i x j q hq),
    Function.extend_apply' _ _ _ (by simp [place])]

end Spare

end ABCHeight.Shift.Setup
