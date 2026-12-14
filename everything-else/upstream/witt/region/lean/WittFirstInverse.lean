import WittFirstStride
import WittArcDiff

/-! # Exact stride for the inverse of a single Witt coordinate -/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector Polynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

private theorem rev_map {R S : Type*} [CommRing R] [CommRing S]
    (h : ℕ) (f : R →+* S) (t : R) (Z : WittVector p R) :
    WittVector.map f (reverseSum h t Z) = reverseSum h (f t) (WittVector.map f Z) := by
  simp only [reverseSum,map_sum,map_mul,map_teichmuller,map_pow,map_neg,map_natCast]

theorem rev_dvd {R : Type*} [CommRing R] [CharP R p]
    (h : ℕ) (u : R) (Z : WittVector p R) :
    u^(p^h) ∣ (reverseSum h u Z).coeff h - (reverseSum h 0 Z).coeff h := by
  let V := (p : WittVector p R)^h * (-Z)^(h+1)
  let A := ∑ t ∈ range h, teichmuller p (u^(h-t-1)) *
    ((p : WittVector p R)^t * (-Z)^(t+1))
  have hv : reverseSum h 0 Z = V := by
    unfold reverseSum
    rw [sum_eq_single h]
    · rw [Nat.sub_self,pow_zero,map_one,one_mul]
    · intro t ht hn
      rw [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp ht)) hn)).ne',teichmuller_zero,zero_mul]
    · intro ht
      exact (ht (mem_range.mpr (Nat.lt_succ_self h))).elim
  have ha : reverseSum h u Z = V + teichmuller p u * A := by
    unfold reverseSum A
    rw [sum_range_succ,Nat.sub_self,pow_zero,map_one,one_mul,add_comm,mul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have hlt := mem_range.mp ht
    rw [← mul_assoc (teichmuller p u),← map_mul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ h-t)]
  have he : ∀ t < h, V.coeff t = (0 : WittVector p R).coeff t := by
    intro t ht
    unfold V
    rw [mul_comm,mul_pow_charP_coeff_zero _ ht,WittVector.zero_coeff]
  have hx := add_coeff_diff V 0 (teichmuller p u*A) h he
  rw [zero_add,WittVector.zero_coeff,sub_zero,scale_coeff] at hx
  rw [ha,hv,sub_eq_iff_eq_add.mp hx,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem inverseTerm_gap (h : ℕ) :
    ReversalGap p ((h+1)*p^h) (p^h) (inverseTerm p h 1 : MP k) := by
  intro v
  let Z := WittVector.mk p v
  let W := WittVector.map (C : k →+* k[X]) Z
  refine ⟨(reverseSum h X W).coeff h,?_,?_⟩
  · have he := rev_map h (C : k →+* k[X]) 0 Z
    rw [map_zero] at he
    have hc : (reverseSum h 0 W).coeff h = C ((-v 0)^((h+1)*p^h)) := by
      unfold W
      rw [← he,WittVector.map_coeff,reverseSum_top]
      rfl
    rw [← hc]
    exact rev_dvd h X W
  · intro t ht
    have hw : WittVector.map (evalRingHom t) W = Z := by
      ext1 j
      exact eval_C
    have hw' : WittVector.mk p (fun j => t⁻¹ ^ p ^ j * v j) = teichmuller p t⁻¹ * Z := by
      ext1 j
      exact (scale_coeff t⁻¹ Z j).symm
    rw [← coe_evalRingHom,← WittVector.map_coeff,rev_map,hw,show evalRingHom t X=t from eval_X,
      reverseSum_eq h ht,scale_coeff,← pow_mul,inverseTerm_eval,hw',pow_one]

end ABCHeight.WittArc
