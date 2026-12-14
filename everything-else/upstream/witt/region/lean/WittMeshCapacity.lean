import WittMeshClass

/-! # The unrounded points on either side of the critical scale -/

namespace ABCHeight.WittArc
open Finset
variable {p b h N M e r n m d : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

lemma pred_capacity (hd : d ≤ h) (hf : p^(h-d) < d) :
    p^h ≤ lowerCapacity p h (p^d-1) := by
  have hp := (Fact.out : p.Prime)
  have HC (d : ℕ) : ∑ t ∈ range d, p^t ≤ p^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ,pow_succ]
      have ht := Nat.mul_le_mul_left (p^d) hp.two_le
      rw [mul_two] at ht
      exact (Nat.add_le_add_right ih _).trans ht
  have hh : d*p^d ≤ lowerCapacity p h (p^d-1)+p^d := by
    calc
      _ = ∑ _t ∈ range d, p^d := by rw [sum_const,card_range,smul_eq_mul]
      _ ≤ ∑ t ∈ range d, (p^t*((p^d-1)/p^t)+p^t) := by
        apply sum_le_sum
        intro t ht
        have h1 := Nat.mod_add_div (p^d-1) (p^t)
        have h2 := Nat.mod_lt (p^d-1) (pow_pos hp.pos t)
        omega
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact Nat.add_le_add (sum_le_sum_of_subset (range_mono hd)) (HC d)
  have hu := Nat.mul_le_mul_right (p^d) hf
  rw [Nat.succ_mul,← pow_add,Nat.sub_add_cancel hd] at hu
  omega

omit [CharP k p] [Infinite k] in
lemma first_to_region {q D : ℕ} (H : FirstPossible k p h b r q D) :
    RegionPoint k p h b r (r+p^h*b+q) (r+(h+1)*(p^h*b)-D) := by
  obtain ⟨Q,R,z,hft,hn,hm,he,hz,hb,hr⟩ := H
  refine ⟨Q,R,z,fun y hy => ⟨hft _ hy,hn _ hy⟩,?_,he,hz,hb,hr⟩
  intro y hy
  have := hm _ hy
  omega

lemma grid_not_necessary (hd : d ≤ h) (hf : p^(h-d) < d) (hb : 0 < b) (hr : r < p) :
    ∃ n m, RegionPoint k p h b r n m ∧ ¬ FineGrid p h d b r n m := by
  have hp := (Fact.out : p.Prime)
  have hh : 0 < h := by omega
  have H := first_to_region ((first_unit_iff (k := k) hh hb hr).mpr (pred_capacity hd hf))
  refine ⟨_,_,H,?_⟩
  rintro ⟨_,_,hgt⟩
  have ht := Nat.mul_le_mul_left (p^d) hgt
  rw [mul_add,mul_left_comm,← mul_assoc (p^d),← pow_add,Nat.add_sub_of_le hd] at ht
  have hu : p^h*b = p^d*(p^(h-d)*b) := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd]
  have hw : (r+p^h*b+(p^d-1)-r)/p^d = p^(h-d)*b := by
    rw [show r+p^h*b+(p^d-1)-r = (p^d-1)+p^h*b by omega,hu,
      Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
      Nat.div_eq_of_lt (by have := pow_pos hp.pos d; omega),zero_add]
  rw [hw,← hu,show h+2=h+1+1 by omega,add_mul (h+1) 1,one_mul] at ht
  have := Nat.mul_div_le (r+(h+1)*(p^h*b)-1-r) (p^d)
  have hpos : 0 < (h+1)*(p^h*b) := by have := hp.pos; positivity
  omega

end ABCHeight.WittArc
