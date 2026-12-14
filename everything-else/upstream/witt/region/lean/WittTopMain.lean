import WittTopShift

/-!
# All degree pairs of inverse principal Witt units

A normalized highest coefficient eliminates the free shift. Together
with the constructive scalar recursion this gives the full region.
-/

noncomputable section
namespace ABCHeight.WittArc

open Mesh Finset TopTerm Spine
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m r b U : ℕ}

theorem RegionPoint.budget (H : RegionPoint k p h b r n m)
    (hh : 0 < h) (hb : 0 < b) :
    ScaledBudget p h b ((n-r)/p) ((m-r)/p) := by
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb',hr⟩ := H
  have hf : ∀ e ∈ Q.support, Fits (h+1) e := fun _ h => (hQ _ h).1
  obtain ⟨P,hP⟩ := strip_exists p r Q
  obtain ⟨y,hy,hy'⟩ := hP.lift hz ((wt_mod p z).trans hr)
  have htop : y h = b := by
    rw [hy',Finsupp.add_apply,Finsupp.single_eq_of_ne (ne_of_gt hh),zero_add] at hb'
    exact hb'
  have hw : Box (h+1) p (p*((n-r)/p)) P := by
    intro e ht
    have hu : wt p e ∈ weights p P := mem_image_of_mem _ ht
    exact ⟨hP.fits hf _ ht,round_allowance (hP.mod_zero hu)
      (weights_le (fun _ h => (hQ _ h).2) (r+wt p e) (hP.pushIndex hu).1)⟩
  have ho := hP.other hf (chart_opposite hf hm he)
  obtain ⟨t,ht,ht'⟩ := P.support.exists_max_image (fun e => e h) ⟨y,hy⟩
  have hle : b ≤ t h := by rw [← htop]; exact ht' _ hy
  obtain ⟨A,B,hA,hB,he',hc⟩ := isolate hw ho ht ht'
  have huu := pure_budget hA hB he' hc hh (hb.trans_le hle)
  intro j hj hw' hf'
  exact (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)) _).trans (huu j hj hw' hf')

theorem region_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧ ScaledBudget p h b ((n-r)/p) ((m-r)/p) := by
  constructor
  · intro H
    exact ⟨(H.ends hh).1,(H.ends hh).2,H.budget hh hb⟩
  · rintro ⟨hn,hm,H⟩
    exact scaled_possible hh hb hr hn hm H

theorem frontier_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (H : Threshold p h U) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧
      (h+2)*(p^(h-1)*b) + greedy p (h-1) ((n-r)/p) U ≤ (n-r)/p + (m-r)/p := by
  rw [region_iff hh hb hr,H.scaled]

end ABCHeight.WittArc
