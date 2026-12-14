import WittSpineWindows

/-! # A finite certificate for an exact degree frontier at every top power -/

namespace ABCHeight.WittArc

open Spine
variable {k : Type*} [Field k] {p b h r n m N M : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

def WindowGuard (p h : ℕ) : Prop :=
  ∀ d, d+1 ≤ h-1 → ∀ a < p^(h-1), p^d ∣ a → ¬ p^(d+1) ∣ a →
    ∀ x < p^d, ∀ z, ¬ p ∣ x.choose z → 2*x < p^d+z →
      lowerCapacity p h (p*(a+z)) < p^h → lowerCapacity p h (p*(a+x)) < p^h+p*x

lemma LucasBounds.scaled (G : LucasBounds p h b N M)
    (W : WindowGuard p h) : ScaledBudget p h b N M := by
  obtain ⟨_,_,E,x,y,A,he,hn,hxy,hg⟩ := G
  intro j hj hw hf
  by_contra! bad
  have hx : x < j := by omega
  have hy : x ≤ y ∧ 0+2*x ≤ E := by
    have hp := (Fact.out : p.Prime)
    apply hg 0 (by rw [Nat.choose_zero_right]; exact hp.not_dvd_one)
    have hF := (lowerCapacity_mono p h (Nat.mul_le_mul_left p hx.le)).trans_lt hf
    rw [add_zero]
    exact hF.trans_le (Nat.le_add_right _ _)
  have hd := low_remove hn hj hw
  obtain ⟨a,ha,hl,hr,hu,hmin⟩ := least_shift hd (by omega)
  suffices lowerCapacity p h (p*(x+a)) < p^h+p*y by
    have := hg _ hu this
    omega
  by_cases hj' : x+a ≤ j
  · exact ((lowerCapacity_mono p h (Nat.mul_le_mul_left p hj')).trans_lt hf).trans_le
      (Nat.le_add_right _ _)
  obtain ⟨d,hde,hdv,hdn⟩ := digit_level ha (hl.trans_lt hj)
  obtain ⟨hx',z,hz,hz',hz''⟩ := window hd hu hl (by omega) hdv hdn hmin
  have hF := (lowerCapacity_mono p h (Nat.mul_le_mul_left p hz'')).trans_lt hf
  rw [Nat.add_comm x]
  exact (W d hde a (hl.trans_lt hj) hdv hdn x hx' z hz hz' hF).trans_le
    (Nat.add_le_add_left (Nat.mul_le_mul_left p hy.1) _)

theorem guarded_frontier (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (W : WindowGuard p h) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧ ScaledBudget p h b ((n-r)/p) ((m-r)/p) := by
  constructor
  · intro H
    obtain ⟨hn,hm⟩ := H.ends hh
    exact ⟨hn,hm,(H.lucas_data hh).scaled W⟩
  · rintro ⟨hn,hm,H⟩
    exact scaled_possible hh hb hr hn hm H

end ABCHeight.WittArc
