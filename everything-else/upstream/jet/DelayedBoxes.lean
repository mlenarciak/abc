module

public import OAI.NumberTheory.ABC.Transport.BoxSpec
public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import all OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Transport.BoxBoundary
import OAI.NumberTheory.ABC.Transport.BoxWord
import Mathlib.Tactic

/-!
Sharp local stability and matching against a distant endpoint.
Uses OpenAI, openai/math 0a7d702, Transport/BoxMain, BoxSpec and
BoxDilation (Apache-2.0) for words and the original prefix estimate.
-/

namespace OAI.NumberTheory.ABC.Transport
namespace Delayed

open scoped Pointwise
open Real Decoder BoxAux

variable {s : ℕ} {L d : ℝ}

/-- Prefix growth uses the scale gap L/(8s). The conjugated small
offset is much smaller, with log margin at least L/8. -/
private theorem short_offset (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j : ℝ)| ≤ exp (L / 4)) :
    Match (fun x : Box s L => x.val * g) (fun x => x.val * g * simple i j)
      (exp (-L / 16)) := by
  have hc : Scales s ((s:ℝ)*L) (L/8) := by
    refine ⟨sc.s_ge,by ring,?_⟩
    linarith only [sc.large_gap, sc.d_ge, sc.d_nonneg]
  have hb : Bound (dil L (g * simple i j * g⁻¹) - 1) (-(L/8)) := by
    have hz : Bound (dil L (simple i j) - 1) (-L+L/4) := by
      apply bound_elem sc.L_nonneg
      rwa [show -L+L/4+L=L/4 by ring]
    have hbudget : (s:ℝ) + ((s:ℝ)+L/4+(-L+L/4)) + L/4 ≤ -(L/8) := by
      linarith only [sc.large_gap, sc.d_ge', sc.d_nonneg]
    have hh := (((bound_prefix sc h).mul hz).mul
      (bound_prefix sc (inv_letters_pow h))).mono hbudget
    rwa [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one] at hh
  rw [show -L/16 = -(L/8/2) by ring]
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    ((Box.match_right hc hb).symm.map (· * g))

public theorem exists_word {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (u : Box s L') :
    ∃ F : ℕ → G s ℤ, F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp (2 * L) ∧
        F (k + 1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j : ℝ)| ≤ exp (L / 4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j)
          (exp (-L / 16)) := by
    have : NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F, h0, hend, hmem, hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F, h0, hend, ?_, ?_⟩
    · intro k
      obtain ⟨_, ⟨i, t, ht, rfl⟩, he⟩ := hstep k
      exact ⟨i, t, (size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size), he⟩
    · intro k i j hj
      exact short_offset sc (hmem k) i j hj

/-- All earlier masks can be matched against the last box at the
same rate, regardless of which depth they came from. -/
public theorem far_match {X Y : ℝ} (hs : 1000 ≤ s)
    (hx : (s:ℝ)^4 ≤ X) (hy : (s:ℝ)^4 ≤ Y/2)
    (gap : (1 + 1/(8*(s:ℝ)))*X ≤ Y) (g : Box s X) :
    Match (fun u : Box s Y => g.val*u.val) (fun u => u.val) (exp (-Y/(32*s))) := by
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hn := (pow_pos hp 4).trans_le hx
  have he : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hxy : X ≤ Y := (le_mul_of_one_le_left hn.le (le_add_of_nonneg_right
    (by positivity : 0 ≤ 1/(8*(s:ℝ))))).trans gap
  have hb : X-Y ≤ -(Y/2/(8*s)) := by
    field_simp at gap ⊢
    linarith only [gap,sub_nonneg.mpr hxy, mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy)]
  rw [show -Y/(32*s) = -(Y/2/(8*s)/2) by ring]
  apply Box.match_left (Scales.of_ge hs hy)
  exact (g.bound_box_sub hxy).mono hb

#print axioms exists_word
#print axioms far_match

end Delayed
end OAI.NumberTheory.ABC.Transport
