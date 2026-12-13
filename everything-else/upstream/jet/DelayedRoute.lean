module

public import DelayedBoxes
public import OAI.NumberTheory.ABC.Transport.ExpansionPath
import all OAI.NumberTheory.ABC.Transport.ExpansionPath
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Decoder.Group
import Mathlib.Tactic

/-!
Postpone the matching of each accumulated factor until the terminal
scale. The single-word traversal is adapted from OpenAI,
openai/math 0a7d702, Transport/ExpansionPath (Apache-2.0).
-/
namespace OAI.NumberTheory.ABC.Transport.Delayed

open Decoder Expansion
open Real (exp log)

variable {C : Type} [AddCommMonoid C] [Preorder C]
variable {s : ℕ} {R : Routing (G s ℤ) C}
variable {J : Type} [Fintype J]

variable {node : J → ℤ} {X : ℝ} {h : C} {ℓ : ℝ}

/-- Traverse one letter. Insert the node offsets via a match, apply
Hermite in blocks, and remove the offsets via another match. -/
private lemma next_letter
    (lines : Lines R node X h ℓ)
    (i : Fin s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X))
    (x y : Box s X → G s ℤ)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (node j)) (exp (-X / 16)))
    (hy : ∀ j, Match y (fun g => y g * simple i (node j)) (exp (-X / 16))) :
    R.ride (fun gj : Box s X × J => x gj.1) (fun gj => y gj.1)
      h (exp (-X / 16) + ℓ + exp (-X / 16)) := by
  let withOffset (z : Box s X → G s ℤ) (gj : Box s X × J) :=
    z gj.1 * simple i (node gj.2)

  have into : R.ride (fun gj => x gj.1) (withOffset x) 0 (exp (-X / 16)) :=
    batch_right (fun j => R.of_match (hx j))
  have along : R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g * simple i (node j)) (fun j => y g * simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out : R.ride (withOffset y) (fun gj => y gj.1) 0 (exp (-X / 16)) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add, add_zero] using R.trans (R.trans into along) out



variable {Y : ℝ}

/-- Follow a word reaching one large-box mask `u`. -/
private lemma next_word (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    (u : Box s Y) :
    R.ride (fun gj : Box s X × J => gj.1.val)
      (fun gj => gj.1.val * u.val)
      (wordLength s • h)
      (wordLength s * (exp (-X / 16) + ℓ + exp (-X / 16))) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := Delayed.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul, zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    refine R.trans ih ?_
    exact next_letter lines i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))


/-- Take one step to Y, retaining the old mask as a translating
factor. Use the complete suffix from Y to Z for each old mask, then
remove that mask against Z. This avoids a match against Y itself. -/
public theorem prepend [Nonempty J] (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    {Z : ℝ} (hZ : (s:ℝ)^4 ≤ Z/2) (hyz : Y ≤ Z)
    {c : C} {a : ℝ} {D : ℕ}
    (tail : Routing.Shuttle R (fun y : Box s Y => y.val) (fun z : Box s Z => z.val) c a D) :
    Routing.Shuttle R (fun g : Box s X => g.val) (fun u : Box s Z => u.val)
      (wordLength s • h + c)
      (wordLength s * (exp (-X / 16) + ℓ + exp (-X / 16)) + exp (-Z/(32*s)) + a)
      (D * Fintype.card (Box s X × J)) := by
  have hd : D ∣ Fintype.card (Fin D) := by simp
  have : NeZero D := ⟨tail.pos.ne'⟩
  obtain ⟨u,hu⟩ := EvenFibers.exists_of_dvd (tail.left.trans hd)
  obtain ⟨v,hv⟩ := EvenFibers.exists_of_dvd (tail.right.trans hd)
  let start (w : Fin D × Box s X × J) := w.2.1.val
  let mid (w : Fin D × Box s X × J) := w.2.1.val * (u w.1).val
  let stop (w : Fin D × Box s X × J) := (v w.1).val
  have follow : R.ride start mid (wordLength s • h)
      (wordLength s * (exp (-X / 16) + ℓ + exp (-X / 16))) :=
    R.batch (fun i => next_word hs hX hY lines (u i))
  have finish : R.ride mid stop c (exp (-Z/(32*s)) + a) := by
    refine batch_right (fun gj => ?_)
    have ht := (tail.leftTranslate gj.1.val).ride hd hu hv
    have hm := far_match hs hX hZ (hY.symm.trans_le hyz) gj.1
    have he := (Routing.Shuttle.of_match R hm).ride (tail.right.trans hd) hv hv
    rw [add_comm (exp _) a]
    simpa only [add_zero] using! R.trans ht he
  rw [← Fintype.card_fin D, ← Fintype.card_prod]
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := v ∘ Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) (hv.comp EvenFibers.fst)
  rw [add_assoc _ (exp _) a]
  exact R.trans follow finish

#print axioms prepend
end OAI.NumberTheory.ABC.Transport.Delayed
