/- Derived from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The tilted layout retains the output mask in the lower right packet. -/
module

public import DigitTransport.Cost.SupportExpand
import all OAI.NumberTheory.ABC.Cost.TailStackRank

/-! Only the output masks of active channels enter the vertical rank. -/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Supported

open scoped Classical
open OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open Real (exp)

variable {I D b V A C F : Type} [Field F] {n : ℕ}

variable (J : Finset (Fin n)) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    [Fintype I] [Fintype D] [Fintype b] [Fintype V]

/-- Horizontal rank bound from the common-kernel splitting.
To use the stack rank lemma we re-attach each transport-axis pair to its packet data:
now we have local matrices of input width Db, and the difference of these local
matrices is exactly the discrepancy of the transport data. -/
public theorem horizontal {lam κ B r : ℝ}
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ J.card)
    (hcost : card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B)))
    (hsplit : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (card (D × b) : ℝ) ^ n)
      (hcut (block m l R f g J)) := by
  let P (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * f (m x) v a
  let Q (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * g i j (l y) v a
  have hpq (i : I) (j : Fin n) :
      Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j := by
    ext
    exact mul_sub ..
  simp only [hpq] at hsplit
  have stack := rank_outer hd hd' hcost hr (fun i => P i - Q i) P hsplit
  have eqn : hcut (block m l R f g J) =
      (vcat (fun i => piKronecker (J.piecewise (P i - Q i) (P i)))).submatrix
        (fun ((i, y), v) => (i, fun j => (y j, v j)))
        (fun (a, x) j => (x j, a j)) := by
    ext ⟨⟨i, y⟩, v⟩ ⟨a, x⟩
    simp only [hcut, block, Matrix.of_apply, Matrix.submatrix_apply, vcat, piKronecker_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J <;> simp [hj, P, Q, mul_sub]
  rw [eqn]
  apply (stack.submatrix _ _).mono
  rw [← mul_assoc, Real.exp_add, mul_comm 2 (n : ℝ), Real.exp_nat_mul]
  have h2 : (2 : ℝ) ≤ exp 2 := by linarith only [Real.add_one_le_exp 2]
  gcongr

private theorem rank_of_rows {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    {Z : Matrix S T F} (r : S → F) (s : S → U) (Y : Matrix U T F)
    (h : ∀ x y, Z x y = r x * Y (s x) y) : LowRank (card U) Z := by
  classical
  have : Z = Matrix.diagonal r * Y.submatrix s id := by
    ext x y
    simpa using h x y
  rw [this]
  exact ((LowRank.height Y).submatrix s id).mul_left _

/-- No output-mask contribution from channels outside J. -/
public theorem vertical [Fintype A] [Fintype C] :
    LowRank (card (I × (Fin n → A) × (J → C)))
      (vcut (tagged (fun y j => l (y j.val)) (block m l R f g J) :
        (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) ×
          (Fin n → V) × (J → C) → F)) := by
  refine rank_of_rows
    (fun (x, i, y) => ∏ j, R i j (y j) (x j))
    (fun (x, i, y) => (i, m ∘ x, fun j : J => l (y j.val)))
    (.of fun (i, α, δ) (a, v, e) => if e = δ then ∏ j,
      if hj : j ∈ J then f (α j) (v j) (a j) - g i j (δ ⟨j, hj⟩) (v j) (a j)
      else f (α j) (v j) (a j) else 0) ?_
  rintro ⟨x, i, y⟩ ⟨a, v, e⟩
  simp only [vcut, Matrix.of_apply, tagged, block]
  split
  · congr 1
    rw [piKronecker_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J <;> simp [hj]
  · rw [mul_zero]

end OAI.NumberTheory.ABC.Cost.Supported
