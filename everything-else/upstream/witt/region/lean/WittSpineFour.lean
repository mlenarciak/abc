import WittSpineSmall

/-!
# Exact classification of the arithmetic guard at h = 4

The guard is a sufficient criterion for a polynomial frontier. Its
failure is only an obstruction to deducing that frontier directly
from the shifted necessary conditions.
-/

namespace ABCHeight.WittArc

open Spine
variable {k : Type*} [Field k] {p b h c r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma divisor_guard (hh : 2 ≤ h) (he : h*c = p+1) : WindowGuard p h := by
  have hc : 0 < c := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at he; omega
  have hc' : c ≤ p := by
    have := Nat.mul_le_mul_right c hh
    rw [he] at this
    omega
  obtain ⟨hl,hu⟩ := capacity_family hh he
  rw [window_guard_iff (b := 1) (by decide)]
  intro N M G j _ hj hw
  have hl' : j < p^(h-2)*c := by
    by_contra! hcontra
    exact hw.not_ge (hu.trans (lowerCapacity_mono p h (Nat.mul_le_mul_left _ hcontra)))
  exact (Nat.add_le_add_left (digit_bound hl' hc' hj) _).trans
    (G.clip_le (by omega) hc hl)

theorem guard_four_iff : WindowGuard p 4 ↔ p=2 ∨ p=5 ∨ p%4=3 := by
  have hp := (Fact.out : p.Prime)
  constructor
  · intro W
    by_contra! hf
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two hf.1
    have := hp.two_le
    exact four_failure (p := p) (c := p/4) (by omega) (by omega) W
  · rintro (rfl|rfl|hp')
    · exact certificate_2_4.1.guard certificate_2_4.2
    · exact certificate_5_4.1.guard certificate_5_4.2
    · exact divisor_guard (c := p/4+1) (by omega) (by omega)

theorem length_six (H : p=2 ∨ p=5 ∨ p%4=3) (hb : 0 < b) (hr : r < p) :
    RegionPoint k p 4 b r n m ↔
      r+p^4*b ≤ n ∧ r+p^4*b ≤ m ∧ ScaledBudget p 4 b ((n-r)/p) ((m-r)/p) :=
  guarded_frontier (by omega) hb hr (guard_four_iff.mpr H)

end ABCHeight.WittArc
