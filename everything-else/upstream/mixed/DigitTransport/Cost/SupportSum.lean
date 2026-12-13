module

public import DigitTransport.Cost.SupportExpand
public import DigitTransport.Cost.SupportWire
import OAI.NumberTheory.ABC.Cost.Geometry

/-! Sum the twice-expanded pieces at a cost of at most 2n times the width. -/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Supported

open OAI.NumberTheory.Transcendence.Tensor
open Restore (quad)
open Real (log)
open Fintype (card)
open scoped Classical

variable {F I D V b A C : Type} [Field F] {n : ℕ}

public theorem combine (s : Scene) (P : UpperPrice F)
    (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    [Fintype I] [Fintype D] [Fintype b] [Fintype V] [Fintype C]
    {p : ℝ}
    (terms : ∀ J : Finset (Fin n), β * n < J.card →
      P.Cheap (quad s.A s.L s.M s.T (Fin n → b) (Fin n → D) (I × (Fin n → D))
        ((Fin n → V) × (J → C)))
        (tagged (fun y j => l (y j.val)) (block m l R f g J))
        (p + dist s.M s.T * log (card (J → C)) - Flat.width s.sites * (2 * n))) :
    P.Cheap (quad s.A s.L s.M s.T (Fin n → b) (Fin n → D) (I × (Fin n → D))
      ((Fin n → V) × (Fin n → C))) (tagged (fun y => l ∘ y) (tailTensor β m l R f g))
      (p + dist s.M s.T * log (card (Fin n → C))) := by
  let L := quad s.A s.L s.M s.T (Fin n → b) (Fin n → D) (I × (Fin n → D))
    ((Fin n → V) × (Fin n → C))
  have hs : L.supp ⊆ s.sites := by
    unfold L quad
    repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp
  rw [recenter]
  refine P.mono' (P.sum s.sites_nonempty hs (b :=
    p + dist s.M s.T * log (card (Fin n → C)) - Flat.width s.sites * (2 * n)) ?_) ?_
  · rintro ⟨K,J⟩
    by_cases h : coeff F β K J = 0
    · simp only [h, mul_zero]
      exact P.zero L _
    exact P.res' (restore P J (fun y => l ∘ y) (block m l R f g J) (terms J (support h)))
      (Layout.res_mul _ (L.pure_const (coeff F β K J)))
  · have hw : 0 ≤ Flat.width s.sites := by rw [s.width_eq_perimeter]; positivity
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [mul_le_mul_of_nonneg_left he
      (mul_nonneg hw (Nat.cast_nonneg n))]

end OAI.NumberTheory.ABC.Cost.Supported
