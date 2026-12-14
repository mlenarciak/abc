import WittMeshRound
import WittFirstMain
import WittFiveUpper

/-!
# The strongest universal divisibility at equality

When the degree sum is minimal, one more digit can sometimes be
forced than in the general independent rounding theorem.
-/

namespace ABCHeight.WittArc
open Finset
variable {p b h N M e r n m : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

lemma capacity_pow (he : e < h) :
    lowerCapacity p h (p^e) = (e+1)*p^e := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [lowerCapacity]
  calc
    _ = ∑ t ∈ range (e+1), p^t * (p^e/p^t) := by
      symm
      refine sum_subset (range_mono he) ?_
      intro t ht hn
      have hte : e < t := by simp only [mem_range] at hn; omega
      rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp hte),mul_zero]
    _ = ∑ _t ∈ range (e+1), p^e := by
      apply sum_congr rfl
      intro t ht
      exact Nat.mul_div_cancel' (pow_dvd_pow p (Nat.le_of_lt_succ (mem_range.mp ht)))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

lemma capacity_pow_lt (he : e < h) :
    lowerCapacity p h (p^e) < p^h ↔ e+1 < p^(h-e) := by
  rw [capacity_pow he]
  conv_rhs => rw [← Nat.mul_lt_mul_right (pow_pos (Fact.out : p.Prime).pos e), ← pow_add,Nat.sub_add_cancel he.le]

lemma RegionPoint.exact_split (hh : 0 < h) (H : RegionPoint k p h b r n m)
    (ht : n+m = (h+2)*(p^h*b)+2*r) :
    n-r=p*((n-r)/p) ∧ m-r=p*((m-r)/p) ∧
    (n-r)/p+(m-r)/p=(h+2)*(p^(h-1)*b) ∧ HasseBounds p h b ((n-r)/p) ((m-r)/p) := by
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb,hr⟩ := H
  have B := hasse_upper (Q := Q) hh (fun _ h => (hQ _ h).1)
    (fun _ h => (hQ _ h).2) hm he hz
  have D := sharp_residue (fun _ h => (hQ _ h).1)
    (fun _ h => (hQ _ h).2) hm he hz hh
  dsimp only at D
  rw [hb,hr] at B D
  obtain ⟨hn',hm',hd,_⟩ := D
  have hu := Nat.mul_le_mul_left p hd
  rw [mul_add,mul_left_comm p (h+2),← mul_assoc p,← pow_succ',Nat.sub_add_cancel hh] at hu
  have hw := Nat.mul_div_le (n-r) p
  have hv := Nat.mul_div_le (m-r) p
  refine ⟨by omega,by omega,?_,B⟩
  apply Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
  rw [mul_add,mul_left_comm p (h+2),← mul_assoc p,← pow_succ',Nat.sub_add_cancel hh]
  omega

theorem RegionPoint.tight_div (he : e < h) (hsmall : e+1 < p^(h-e))
    (H : RegionPoint k p h b r n m) (ht : n+m = (h+2)*(p^h*b)+2*r) :
    p^(e+1) ∣ n-r ∧ p^(e+1) ∣ m-r := by
  obtain ⟨hn,hm,hD,_,_,E,hE,hg⟩ := H.exact_split (by omega) ht
  have HH : p^e ∣ (n-r)/p ∧ p^e ∣ (m-r)/p := by
    cases e with
    | zero => simp
    | succ e =>
      have hc : lowerCapacity p h (p*(E+p^e)) < p^h := by
        rw [show E=0 by omega,zero_add,← pow_succ']
        exact (capacity_pow_lt he).mpr hsmall
      obtain ⟨hu,hv⟩ := hg e he hc
      rw [show E=0 by omega] at hu hv
      exact ⟨Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hu),
        Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hv)⟩
  rw [hn,hm,pow_succ']
  exact ⟨mul_dvd_mul_left _ HH.1,mul_dvd_mul_left _ HH.2⟩

end ABCHeight.WittArc
