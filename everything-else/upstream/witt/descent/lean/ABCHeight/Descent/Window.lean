import ABCHeight.Descent.Shift

/-!
# Keeping all translated support in the prescribed slot interval
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {F σ : Type*} [CommRing F]

def outside (w : σ → ℕ) (r : ℕ) (i : σ) : ℝ := if w i ≤ r then 0 else 1

lemma outside_nonneg (w : σ → ℕ) (r : ℕ) (i : σ) : 0 ≤ outside w r i := by
  unfold outside; split <;> simp

lemma outside_eq {w : σ → ℕ} {r : ℕ} {i : Option σ} :
    charge 0 (outside w r) i = 0 ↔ slotCost w ((r:ℝ)+2) i := by
  cases i with
  | none => simp [charge,slotCost]
  | some i => simp [charge,outside,slotCost]

lemma range_iff {w : σ → ℕ} {r : ℕ} {P : ZP σ F} :
    InRange w ((r:ℝ)+2) P ↔ Cap (charge 0 (outside w r)) 0 P := by
  constructor
  · intro h d hd
    rw [Finsupp.weight_apply,Finsupp.sum]
    apply Finset.sum_nonpos
    intro i hi
    rw [outside_eq.mpr (h d hd i hi),smul_zero]
  intro h d hd i hi
  rw [← outside_eq]
  have hv := h d hd
  rw [Finsupp.weight_apply,Finsupp.sum] at hv
  have hn : ∀ j, 0 ≤ charge 0 (outside w r) j := by
    intro j
    cases j with
    | none => exact le_rfl
    | some j => exact outside_nonneg w r j
  have hs := Finset.single_le_sum (f:=fun j => d j • charge 0 (outside w r) j)
    (fun j _ => nsmul_nonneg (hn j) _) hi
  have he := hs.trans hv
  rw [nsmul_eq_mul] at he
  have hp : (0:ℝ) < d i := by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  exact le_antisymm (nonpos_of_mul_nonpos_right he hp) (hn _)

variable [Nontrivial F]

lemma InRange.translate_all {w : σ → ℕ} {r : ℕ} {P : ZP σ F}
    (h : InRange w ((r:ℝ)+2) P) (c : F) : InRange w ((r:ℝ)+2) (translate w c P) := by
  rw [range_iff] at h ⊢
  let V := charge 0 (outside w r)
  have hc : Cap V 0 (X none : ZP σ F) := Cap.var V none
  refine h.subst _ ?_
  intro i
  cases i with
  | none => exact hc
  | some i =>
    have hv : Cap V (outside w r i) (X (some i) : ZP σ F) := Cap.var V _
    exact hv.add (((hc.pow (w i)).const_mul c).mono
      (by rw [smul_zero]; exact outside_nonneg w r i))

end ABCHeight.Descent.Tangent
