module

public import FilPrefix

/-!
Absorb a short right offset at every prefix by conjugating back to
the initial box. Since the scalar letter has an independent bound,
the loss relative to the box scale is at most one eighth of that scale
in transferring the larger scale to the smaller.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real
open scoped Pointwise
open OAI.NumberTheory.ABC.Transport.BoxAux (Scales prefixes)
open OAI.NumberTheory.ABC.Transport (wordLength Match)

variable {s : ℕ} [NeZero s] {L Y : ℝ} {a : Mask s}

theorem conjugate_A (g : Mask s) (h : ℤ) :
    g * A s h * g⁻¹ = vector (shift g.z (spike 0 h)) := by
  apply Mask.ext
  · rw [col_mul, col_mul, z_mul, col_inv]
    change g.col + shift g.z (spike 0 h) + shift (g.z + 0) (-(shift (-g.z) g.col)) =
      shift g.z (spike 0 h)
    rw [add_zero, shift_neg_vec, ← shift_add, add_neg_cancel, shift_zero]
    abel
  · simp [A,vector]

omit [NeZero s] in
theorem conjugate_B (g : Mask s) (h : ℤ) :
    g * B s h * g⁻¹ = ⟨-bend h g.col,h⟩ := by
  apply Mask.ext
  · rw [col_mul, col_mul, z_mul, col_inv]
    change g.col + shift g.z 0 + shift (g.z + h) (-(shift (-g.z) g.col)) =
      -bend h g.col
    rw [shift_zero_vec,add_zero,shift_neg_vec,← shift_add, add_comm g.z, add_neg_cancel_right,
      bend]
    abel
  · simp [B, add_comm]

omit [NeZero s] in
private theorem enough (hs : 1000 ≤ s) (hL : (s:ℝ)^6 ≤ L) :
    growth s + 5*(s:ℝ)^2 + s + 3 ≤ L/8 := by
  apply le_trans _ (div_le_div_of_nonneg_right hL (by norm_num))
  unfold growth maxDigit reserve unitCost
  have hh : (1000:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
  rw [← he, ← sub_nonneg]
  ring_nf
  positivity

omit [NeZero s] in
theorem scale_order (hs : 1000 ≤ s) (hL : (s:ℝ)^6 ≤ L)
    (hy : Y = (1+1/(8*(s:ℝ)))*L) :
    0 ≤ L ∧ L ≤ Y ∧ s*(Y-L) = L/8 ∧ max (Y+maxDigit s) (Y+1) ≤ 2*L := by
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hl := (pow_pos hp 6).trans_le hL
  have hg : L ≤ Y := hy.symm ▸ le_mul_of_one_le_left hl.le (le_add_of_nonneg_right (by positivity))
  have hs' : (1000:ℝ) ≤ s := by exact_mod_cast hs
  have hh : s*(Y-L) = L/8 := by rw [hy]; field_simp; ring
  have hu : Y-L ≤ L/8 := by
    rw [← hh]
    exact le_mul_of_one_le_left (sub_nonneg.mpr hg) (by linarith)
  have ha := enough hs hL
  have hm : maxDigit s + 1 ≤ L/8 := by
    unfold growth at ha
    nlinarith [show 0 ≤ ((s:ℝ)+1)*(1+(s:ℝ)^2) by positivity]
  have hi : 0 ≤ maxDigit s := by unfold maxDigit reserve unitCost; positivity
  exact ⟨hl.le,hg,hh,max_le (by linarith) (by linarith)⟩

theorem conjugate_small (hs : 1000 ≤ s) (hL : (s:ℝ)^6 ≤ L)
    (hy : Y = (1+1/(8*(s:ℝ)))*L) (ha : a ∈ alphabet s Y ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j:ℝ)| ≤ exp (L/4)) :
    Small L (-2*(L/8)) (a * simple i j * a⁻¹) := by
  obtain ⟨hl,hg,hh,_⟩ := scale_order hs hL hy
  have hy' := hl.trans hg
  have hb := enough hs hL
  obtain ⟨hz,hv⟩ := prefix_bound hs hy' ha
  have hu : L/4 ≤ Y := by linarith
  unfold simple
  split
  · rw [conjugate_A]
    constructor
    · have h := (Size.first (s:=s) hj Y).shift hz (by positivity)
        (show (0:ℝ) ≤ 1+(s:ℝ)^2 by positivity) (by linarith)
      refine (h.rescale hg).mono ?_
      rw [hh]
      have h₀ : 0 ≤ maxDigit s := by unfold maxDigit reserve unitCost; positivity
      unfold growth at hb
      nlinarith only [hb,h₀,hg,hl,Nat.cast_nonneg (α:=ℝ) s,sq_nonneg (s:ℝ)]
    · change |((0:ℤ):ℝ)| ≤ _
      simp; positivity
  · rw [conjugate_B]
    constructor
    · have h := hv.bend hj (by positivity) (show (0:ℝ) ≤ 0 from le_rfl) (by linarith)
      refine (h.neg.rescale hg).mono ?_
      rw [hh]
      nlinarith only [hb,hg,hl,sq_nonneg (s:ℝ)]
    · exact hj.trans (exp_le_exp.mpr (by linarith))

theorem match_offset (hs : 1000 ≤ s) (hL : (s:ℝ)^6 ≤ L)
    (hy : Y = (1+1/(8*(s:ℝ)))*L) (ha : a ∈ alphabet s Y ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j:ℝ)| ≤ exp (L/4)) :
    Match (fun g : Box s L => g.val * a)
      (fun g => g.val * a * simple i j) (exp (-L/16)) := by
  have hh : (1000:ℝ) ≤ s := by exact_mod_cast hs
  have sc : Scales s (s*L) (L/8) := by
    refine ⟨hh,by ring,?_⟩
    refine le_trans ?_ (div_le_div_of_nonneg_right hL (by norm_num))
    obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
    rw [← he, ← sub_nonneg]
    ring_nf
    positivity
  have h := Box.match_right sc (scale_order hs hL hy).1
    (conjugate_small hs hL hy ha i j hj)
  rw [show -L/16 = -(L/8/2) by ring]
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using h.symm.map (· * a)

theorem exists_word (hs : 1000 ≤ s) (hL : (s:ℝ)^6 ≤ L)
    (hy : Y = (1+1/(8*(s:ℝ)))*L) (x : Box s Y) :
    ∃ F : ℕ → Mask s, F 0 = 1 ∧ F (wordLength s) = x.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t:ℝ)| ≤ exp (2*L) ∧ F (k+1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j:ℝ)| ≤ exp (L/4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j) (exp (-L/16)) := by
  obtain ⟨hl,hg,_,hz⟩ := scale_order hs hL hy
  obtain ⟨F,h0,hf,hm,hstep⟩ := prefixes _ one_letters (x.word (hl.trans hg))
  refine ⟨F,h0,hf,?_,fun k => match_offset hs hL hy (hm k)⟩
  intro k
  obtain ⟨z,ht,he⟩ := hstep k
  obtain ⟨i,t,_,hh,rfl⟩ := letter_simple (by omega) ht
  exact ⟨i,t,hh.trans (exp_le_exp.mpr hz),he⟩

#print axioms exists_word
#print axioms Box.far_match

end ABCHeight.Filiform
