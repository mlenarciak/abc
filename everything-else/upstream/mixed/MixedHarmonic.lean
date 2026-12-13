module
public import MixedCombine

/-! No null vector on a low real layer. The same square test works over large finite fields. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Mixed.Row
open Finset OAI.NumberTheory.ABC.Polar
variable {I J C : Type} [Fintype I] [Fintype C] [Fintype J]
local notation "V" => Vec (I × C) ℝ
local notation "W" => (J × C → V)

theorem scalar_lower (A : I → J → ℤ) (r : ℕ) (y : W)
    (hy : ∀ a, scopedVec r (y a)) :
    ∑ h, ∑ m ∈ box I C r, mass r m * quad A r m (fun j => y (j,h) m) ≤
    ∑ a, bracket r (y a) (lap A r y a) := by
  rw [lap_expand A r y hy]
  have hnn := sum_nonneg (s := univ) (fun a _ => sum_nonneg (s := univ)
    (fun b _ => br_nonneg r (grad A b (y a))))
  refine le_trans ?_ (le_add_of_nonneg_right hnn)
  refine le_trans ?_ (sum_le_sum (fun i _ => corner_lower r i (frame A y i)))
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun h _ => ?_
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun m _ => ?_
  unfold quad
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  simp only [frame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem real_harmonic [Nonempty I] {A : I → J → ℤ} {r d : ℕ}
    (hA : Moments A) (hr : 0 < r) (hd : 100 * d ≤ Fintype.card I * r)
    (y : W) (hy : ∀ a, Layer (safe r) (fun _ => 1) 1 d (y a))
    (hz : ∀ a m, y a m ≠ 0 → lap A r y a m = 0) : y = 0 := by
  have hh := scalar_lower A r y (fun a m hn => (hy a m hn).1)
  have he (a : J × C) : bracket r (y a) (lap A r y a) = 0 := by
    refine sum_eq_zero fun m _ => ?_
    by_cases h : y a m = 0
    · simp [h]
    · simp [hz a m h]
  simp only [he, sum_const_zero] at hh
  let z (h : C) (m : Mon (I × C)) := fun j => y (j,h) m
  have hp (h : C) (m : Mon (I × C)) (hne : z h m ≠ 0) :
      0 < mass r m * quad A r m (z h m) := by
    obtain ⟨j,hj⟩ : ∃ j, y (j,h) m ≠ 0 := by
      by_contra! hz'
      exact hne (funext hz')
    obtain ⟨h1,h2⟩ := hy _ _ hj
    exact mul_pos (mass_pos ..) (quad_pos hA hr h1 (by omega) hne)
  have hn (h : C) (m : Mon (I × C)) : 0 ≤ mass r m * quad A r m (z h m) := by
    by_cases h0 : z h m = 0
    · simp [h0, quad]
    · exact (hp h m h0).le
  funext a m
  rcases a with ⟨j,h⟩
  by_contra hne
  have h1 : z h m ≠ 0 := fun h0 => hne (congrFun h0 j)
  have hs : m ∈ box I C r := mem_box.mpr (hy (j,h) m hne).1
  have hpos : 0 < ∑ k, ∑ n ∈ box I C r, mass r n * quad A r n (z k n) :=
    sum_pos' (fun k _ => sum_nonneg (fun n _ => hn k n))
      ⟨h, mem_univ _, sum_pos' (fun n _ => hn h n) ⟨m, hs, hp h m h1⟩⟩
  exact hpos.not_ge hh

end ABCHeight.Mixed.Row
