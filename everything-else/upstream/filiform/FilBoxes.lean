module

public import FilGroup
public import OAI.NumberTheory.ABC.Transport.BoxArithmetic
public import OAI.NumberTheory.ABC.Transport.Match
public import Mathlib.Algebra.BigOperators.Intervals
import OAI.NumberTheory.Transcendence.AGL.Tile

/- Adapted in part from OpenAI, openai/math 0a7d702,
   Transport/BoxSpec.lean and Transport/BoxBoundary.lean (Apache-2.0). -/

/-!
Rectangles for the integral masks. There is one extra weight-one
coordinate and one coordinate of each weight 1 through s.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real OAI.NumberTheory.ABC.Transport.BoxAux
open OAI.NumberTheory.ABC.Transport (Match)

abbrev Dim (s : ℕ) := Option (Fin s)

variable {s : ℕ}

def weight : Dim s → ℕ
  | none => 1
  | some i => i.val+1

def entry (m : Mask s) : Dim s → ℤ
  | none => m.z
  | some i => m.col i

theorem entry_ext {g h : Mask s} (e : ∀ i, entry g i = entry h i) : g = h :=
  Mask.ext (funext fun j => e (some j)) (e none)

def boxWidth (B : ℝ) (i : Dim s) : ℕ := ⌈exp (weight i * B)⌉₊

structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Dim s) → Fin (boxWidth L r)

namespace Box
variable {L B d : ℝ}

def equivCoord : Box s L ≃ ((r : Dim s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Box s L) := Fintype.ofEquiv _ equivCoord.symm

instance : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩

def val (g : Box s L) : Mask s :=
  ⟨fun i => (g.coord (some i)).val,(g.coord none).val⟩

theorem entry_val (g : Box s B) (r : Dim s) : entry g.val r = (g.coord r).val := by
  cases r <;> rfl

theorem val_injective : Function.Injective (val : Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g : Mask s => entry g r) h
  simpa [entry_val] using he

theorem coord_lt (g : Box s B) (r : Dim s) :
    ((g.coord r).val : ℝ) < exp (weight r * B) :=
  Nat.lt_ceil.mp (g.coord r).isLt

theorem val_exists (g : Mask s)
    (h : ∀ r, 0 ≤ entry g r ∧ entry g r < boxWidth B r) :
    ∃ x : Box s B, x.val = g := by
  let x : Box s B := ⟨fun r => ⟨(entry g r).toNat, by have := h r; omega⟩⟩
  refine ⟨x, entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1

theorem inside (x : Box s B) (i : Dim s) : |(entry x.val i : ℝ)| ≤ exp (weight i * B) := by
  rw [entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact (x.coord_lt i).le

theorem sum_weight (hs : 1 ≤ s) :
    ∑ i : Dim s, (weight i : ℝ) = 1 + (s:ℝ)*(s+1)/2 := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Finset.sum_range_id_mul_two s)
  rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hs] at h
  rw [Fintype.sum_option]
  simp only [weight, Nat.cast_one, Nat.cast_add, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ))]
  push_cast at h
  linarith

theorem card_bound (sc : Scales s L d) :
    log (Fintype.card (Box s L)) ≤ 51/100 * (s:ℝ)^2 * L := by
  have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ r : Dim s, exp (1 + weight r * L) :=
        Finset.prod_le_prod₀ (by intros; positivity)
          (fun r _ => ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) sc.L_nonneg))
    _ ≤ _ := by
      have hs := sc.s_ge
      have hs' : 1 ≤ s := by exact_mod_cast (show 1 ≤ (s:ℝ) from by linarith)
      rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, sum_weight hs']
      push_cast
      have hh : (s:ℝ)+1 + (1 + s*(s+1)/2 : ℝ) ≤ 51/100 * (s:ℝ)^2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hh sc.L_nonneg
      nlinarith [sc.L_one]

theorem root_card_aux (s : ℕ) :
    Fintype.card (Dim s) ≤ (s + 1) ^ 2 := by
  rw [Fintype.card_option, Fintype.card_fin]
  exact Nat.le_self_pow (by decide) _

private def margin (B d : ℝ) (r : Dim s) : ℕ :=
  ⌊exp (s - d + weight r * B)⌋₊

private def boundary (d : ℝ) (x : Box s B) : Prop :=
  ∃ r, (x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val + margin B d r

open OAI.NumberTheory.Transcendence in
private theorem rare_boundary (sc : Scales s L d) :
    Rare ⌈exp (d / 2)⌉₊ (fun x : Box s B => boundary d x) := by
  let A := ⌈exp (d / 2)⌉₊
  have h (r : Dim s) :
      A * Fintype.card (Dim s) * 2 * margin B d r ≤ boxWidth B r := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ A * ((s : ℝ) + 1) ^ 2 * 2 * exp (s - d + weight r * B) := by
        gcongr
        · exact_mod_cast root_card_aux s
        · exact Nat.floor_le (exp_pos _).le
      _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
  have hall : Rare A (fun f : (r : Dim s) → Fin (boxWidth B r) =>
      ∃ r, (f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val + margin B d r) :=
    Rare.exists fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
      (Rare.fin_boundary (h r))
  exact hall.equiv equivCoord

private theorem boundary_card (sc : Scales s L d) :
    (Nat.card {x : Box s B // boundary d x} : ℝ) ≤
      exp (-(d / 2)) * Fintype.card (Box s B) := by
  apply le_of_mul_le_mul_left _ (exp_pos (d / 2))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    ← Nat.card_eq_fintype_card]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (by rw [← Nat.cast_mul, Nat.cast_le]; exact rare_boundary sc)

/-- Any injective perturbation whose displacement is small after dilation
admits a match. -/
theorem match_of_displacement (sc : Scales s L d)
    {f : Box s B → Mask s}
    (hi : Function.Injective f)
    (hf : ∀ x r, |(entry (f x) r : ℝ) - entry x.val r| ≤ exp (s - d + weight r * B)) :
    Match f val (exp (-(d / 2))) := by
  apply Match.of_partial hi _ (boundary_card sc)
  intro x hx
  apply val_exists
  intro r
  have near : (entry (f x) r - entry x.val r).natAbs ≤ margin B d r := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    exact hf x r
  rw [entry_val] at near
  unfold boundary at hx
  push Not at hx
  specialize hx r
  omega

end Box
end ABCHeight.Filiform
