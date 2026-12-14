import WittSpineCertificate
import WittSpineFamily
import WittSpineLimit

/-! # Exact degree regions from short arithmetic certificates -/

namespace ABCHeight.WittArc

open Spine
variable {k : Type*} [Field k] {p b h r n m U : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

theorem place_certificate_iff (hb : 0 < b) (H : Threshold p h U) :
    (∀ d, d+1 ≤ h-1 → ∃ X, PlaceCheck p h U d X) ↔
      (∀ N M, LucasBounds p h b N M → ScaledBudget p h b N M) := by
  rw [← window_guard_iff hb]
  exact ⟨H.guard,fun W _ hd => H.place_of_guard W hd⟩

theorem greedy_frontier (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (H : Threshold p h U) (test : ∀ d, d+1 ≤ h-1 → ∃ X, PlaceCheck p h U d X) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧
      (h+2)*(p^(h-1)*b) + greedy p (h-1) ((n-r)/p) U ≤ (n-r)/p + (m-r)/p := by
  rw [guarded_frontier hh hb hr (H.guard test),H.scaled]

end ABCHeight.WittArc
