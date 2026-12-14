import WittStretchGap
import WittExactRound

/-! # Sharp simultaneous rounding at every admissible power of the characteristic -/

noncomputable section
namespace ABCHeight.WittArc

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h j n m : ℕ} {Q R : MP k} {z : Exp}

theorem sharp_power_exact (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support)
    (hj : 0 < j) (hle : j ≤ h) (room : j ≤ p^(h-j)) :
    (h+2)*(p^(h-j)*z h) ≤ (n-z 0%p)/p^j + (m-z 0%p)/p^j :=
  sharp_cut_of_stretch hQ hn hm he hz hj hle room (stretchGap_eventually h)

end ABCHeight.WittArc
