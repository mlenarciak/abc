module

public import DigitTransport.Cost.SlantedMask

/-!
# Active channels of a high-order discrepancy

First expand around the output factors and discard all orders ≤ βn, as
in the decoder. Re-expand the surviving terms around the input factors.
In a term supported on J only those output sections with index in J
still occur. We retain the two subset indices to work in any characteristic.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Supported

open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical

variable {F I D V b A C : Type} [Field F] {n : ℕ}

variable (F) in
/-- Each pair of subsets contributes a sign or zero. -/
@[expose] public def coeff (β : ℝ) (K J : Finset (Fin n)) : F :=
  if β * n < K.card then
    (∏ j ∈ J, if j ∈ K then (1 : F) else -1) *
      ∏ j ∈ Jᶜ, if j ∈ K then (0 : F) else 1
  else 0

public theorem support {β : ℝ} {K J : Finset (Fin n)} (h : coeff F β K J ≠ 0) :
    β * n < J.card := by
  unfold coeff at h
  split at h
  next hk =>
    have inc : K ⊆ J := by
      intro j hj
      by_contra he
      apply h
      rw [Finset.prod_eq_zero (s := Jᶜ)
        (f := fun z => if z ∈ K then (0 : F) else 1) (mem_compl.mpr he) (ite_eq_left hj), mul_zero]
    exact lt_of_lt_of_le hk (Nat.cast_le.mpr (card_le_card inc))
  next => exact (h rfl).elim

private theorem parts (β : ℝ) (K : Finset (Fin n)) (f g : Fin n → F) :
    (if β * n < K.card then ∏ j, K.piecewise (f - g) g j else 0) =
      ∑ J : Finset (Fin n), coeff F β K J * ∏ j, J.piecewise (f - g) f j := by
  by_cases hk : β * n < K.card
  · rw [ite_eq_left hk]
    let a (j : Fin n) : F := if j ∈ K then 1 else -1
    let d (j : Fin n) : F := if j ∈ K then 0 else 1
    have hu : K.piecewise (f-g) g = fun j => a j * (f - g) j + d j * f j := by
      funext j
      by_cases hj : j ∈ K <;> simp [hj, a, d]
    rw [hu, Fintype.prod_add]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.prod_piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, coeff, ite_eq_left hk]
    unfold a d
    ring
  · simp [coeff, hk]

/-- Matrix form of the second expansion. -/
public theorem tail_recenter (β : ℝ) (f g : Fin n → Matrix V b F) (v : Fin n → V)
    (a : Fin n → b) :
    tail β f g v a =
      ∑ K : Finset (Fin n), ∑ J : Finset (Fin n),
        coeff F β K J * piKronecker (J.piecewise (f - g) f) v a := by
  simp only [tail, Matrix.sum_apply, Finset.sum_filter, piKronecker_apply]
  refine Finset.sum_congr rfl fun K _ => ?_
  have app (P : Prop) [Decidable P] (M N : Matrix V b F) (x : V) (y : b) :
      (if P then M else N) x y = if P then M x y else N x y := by
    split <;> rfl
  simpa only [piecewise, Pi.sub_apply, Matrix.sub_apply, app] using
    parts β K (fun j => f j (v j) (a j)) (fun j => g j (v j) (a j))

variable (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)

/-- The input factor outside J and the discrepancy on J. -/
@[expose] public def block (J : Finset (Fin n)) : TailIdx n I D b V → F :=
  fun (a, x, (i, y), v) =>
    (∏ j, R i j (y j) (x j)) *
      piKronecker (J.piecewise ((fun j => f (m (x j))) - (fun j => g i j (l (y j))))
        (fun j => f (m (x j)))) v a

/-- Reassembly on the full output mask. -/
public theorem recenter (β : ℝ) :
    tagged (fun y => l ∘ y) (tailTensor β m l R f g) =
      ∑ z : Finset (Fin n) × Finset (Fin n),
        fun x => tagged (fun y => l ∘ y) (block m l R f g z.2) x * coeff F β z.1 z.2 := by
  funext ⟨a, x, ⟨i, y⟩, v, e⟩
  by_cases he : e = l ∘ y
  · simp only [Fintype.sum_prod_type, Finset.sum_apply, tagged, block, tailTensor,
      ite_eq_left he, tail_recenter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => ?_
    ring
  · simp [Finset.sum_apply, tagged, he]

end OAI.NumberTheory.ABC.Cost.Supported
