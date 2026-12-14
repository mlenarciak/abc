import WittStretchTop
import Mathlib.Algebra.Polynomial.Expand

/-! # A surviving coefficient of the binomial profile via interpolation -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime]
    {I : Finset ℕ} {f : ℕ → MP k} {N i : ℕ} {d : Exp}

theorem TopAt.stretch_extract [Infinite k] {D T b : ℕ} {c : k} (hc : c ≠ 0)
    (hb : (T.choose b : k) ≠ 0)
    (A F : k → Polynomial k) (hA : ∀ z, TopAt (A z) D (c*(z^p+1)^T))
    (hF : ∀ r z, (F r).eval z = (A z).eval r) :
    ∃ r, (F r).coeff (p*(T-b)) ≠ 0 := by
  classical
  obtain ⟨s,_,hs⟩ :=
    (Set.infinite_univ : (Set.univ : Set k).Infinite).exists_subset_card_eq (D+1)
  let w (t : k) := (∏ u ∈ s.erase t, (t-u))⁻¹
  have he : C c * (1+X^p)^T = ∑ t ∈ s, C (w t) * F t := by
    apply Polynomial.funext
    intro z
    have hd : (A z).degree < (s.card : WithBot ℕ) := by
      refine degree_le_natDegree.trans_lt ?_
      rw [hs]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hA z).1)
    have hi : Set.InjOn (fun t : k => t) s := Set.injOn_id _
    have H := Lagrange.coeff_eq_sum hi hd
    rw [hs,Nat.add_sub_cancel] at H
    rw [eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_pow,eval_X,add_comm 1,← (hA z).2,H,eval_finsetSum]
    apply Finset.sum_congr rfl
    intro t _
    rw [eval_mul,eval_C,hF,div_eq_mul_inv,mul_comm]
  have hle : b ≤ T := Nat.choose_ne_zero_iff.mp
    (fun h => hb (by rw [h,Nat.cast_zero]))
  have hcoef := coeff_expand_mul' (Fact.out : p.Prime).pos
    ((1+X)^T : Polynomial k) (T-b)
  rw [map_pow,map_add,map_one,expand_X,coeff_one_add_X_pow,Nat.choose_symm hle] at hcoef
  by_contra! h
  apply mul_ne_zero hc hb
  have hh := congrArg (fun P => (P : Polynomial k).coeff (p*(T-b))) he
  simpa only [coeff_C_mul,hcoef,finsetSum_coeff,h,mul_zero,Finset.sum_const_zero] using hh

end ABCHeight.WittArc
