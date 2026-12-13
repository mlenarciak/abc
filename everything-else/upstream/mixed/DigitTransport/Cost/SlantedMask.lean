/- Derived from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The tilted layout retains the output mask in the lower right packet. -/
module

public import OAI.NumberTheory.ABC.Cost.TailCuts
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Put the output mask in the lower right packet

The horizontal cut only gains some zero rows. The label factoring the
vertical cut already determines the new output, so its rank bound also
survives unchanged.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Classical

section

variable {F I X Y δ B V : Type} [Zero F] (l : Y → δ)
  (U : B × X × (I × Y) × V → F)

@[expose] public def tagged : B × X × (I × Y) × V × δ → F :=
  fun (p, x, (i, y), v, e) => if e = l y then U (p, x, (i, y), v) else 0

end

public theorem rank_hcut_tagged {F I X Y δ B V : Type} [Field F]
    [Fintype I] [Fintype X] [Fintype Y] [Fintype V] [Fintype B] [Fintype δ]
    (l : Y → δ) {U : B × X × (I × Y) × V → F} {r : ℝ} (h : LowRank r (hcut U)) :
    LowRank r (hcut (tagged l U)) := by
  let a : (I × Y) × V × δ → F := fun ((_, y), _, e) => if e = l y then 1 else 0
  let s : (I × Y) × V × δ → (I × Y) × V := fun (m, v, _) => (m, v)
  have heq : hcut (tagged l U) = Matrix.diagonal a * (hcut U).submatrix s id := by
    ext ⟨⟨i, y⟩, v, e⟩ ⟨p, x⟩
    by_cases he : e = l y <;> simp [hcut, tagged, a, s, he]
  rw [heq]
  exact (h.submatrix s id).mul_left _

variable {I D b V A C F : Type} [Field F] {n : ℕ}

variable (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    [Fintype I] [Fintype D] [Fintype b] [Fintype V]

private theorem rank_of_rows {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    {Z : Matrix S T F} (r : S → F) (s : S → U) (Y : Matrix U T F)
    (h : ∀ x y, Z x y = r x * Y (s x) y) : LowRank (card U) Z := by
  classical
  have : Z = Matrix.diagonal r * Y.submatrix s id := by
    ext x y
    simpa using h x y
  rw [this]
  exact ((LowRank.height Y).submatrix s id).mul_left _

/-- Vertical rank, retaining the new mask in the lower packet. -/
public theorem rank_vcut_tagged [Fintype A] [Fintype C] :
    LowRank (card (I × (Fin n → A) × (Fin n → C)))
      (vcut (tagged (fun y => l ∘ y) (tailTensor β m l R f g))) := by
  refine rank_of_rows
    (fun (x, i, y) => ∏ j, R i j (y j) (x j))
    (fun (x, i, y) => (i, m ∘ x, l ∘ y))
    (.of fun (i, α, δ) (a, v, e) =>
      if e = δ then tail β (f ∘ α) (fun j => g i j (δ j)) v a else 0) ?_
  rintro ⟨x, i, y⟩ ⟨a, v, e⟩
  simp only [vcut, Matrix.of_apply, tagged]
  split
  · rfl
  · rw [mul_zero]

end OAI.NumberTheory.ABC.Cost
