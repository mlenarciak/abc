import WittSpineClip

/-! # An exact frontier whenever the first capacity crossing has one digit -/

namespace ABCHeight.WittArc

open Spine
variable {k : Type*} [Field k] {p b h r n m N M d c : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma LucasBounds.clip_le (G : LucasBounds p h b N M)
    (hd : d+1 ≤ h-1) (hc : 0 < c)
    (hl : lowerCapacity p h (p*(p^d*c-1)) < p^h) :
    (h+2)*(p^(h-1)*b)+clip p d c N ≤ N+M := by
  obtain ⟨_,_,E,x,y,A,he,hn,hxy,hg⟩ := G
  by_cases hx : x ≤ clip p d c N
  · have hb := shift_clip hd hn hx
    have hu := clip_lt (p := p) (d := d) (N := N) hc
    have hw := (lowerCapacity_mono p h (Nat.mul_le_mul_left p
      (show x+(clip p d c N-x) ≤ p^d*c-1 by omega))).trans_lt hl
    have hh := hg _ hb (hw.trans_le (Nat.le_add_right _ _))
    omega
  · omega

/-- The criterion is exact without any bound on top exponent, residue
or number of coarse intervals traversed. -/
theorem one_digit_iff (hd : d+1 ≤ h-1) (hc : 0 < c) (hc' : c ≤ p)
    (hl : lowerCapacity p h (p*(p^d*c-1)) < p^h)
    (hu : p^h ≤ lowerCapacity p h (p*(p^d*c)))
    (hb : 0 < b) (hr : r < p) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧
      (h+2)*(p^(h-1)*b) + clip p d c ((n-r)/p) ≤ (n-r)/p + (m-r)/p := by
  have hh : 0 < h := by omega
  constructor
  · intro H
    obtain ⟨hn,hm⟩ := H.ends hh
    exact ⟨hn,hm,(H.lucas_data hh).clip_le hd hc hl⟩
  · rintro ⟨hn,hm,hb'⟩
    apply scaled_possible hh hb hr hn hm
    intro j _ hj hw
    have hl' : j < p^d*c := by
      by_contra! hcontra
      exact hw.not_ge (hu.trans (lowerCapacity_mono p h (Nat.mul_le_mul_left _ hcontra)))
    exact (Nat.add_le_add_left (digit_bound hl' hc' hj) _).trans hb'

end ABCHeight.WittArc
