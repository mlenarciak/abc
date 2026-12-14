import WittStretchCut
import WittStretchLower

/-!
# Exact cutoff for universal simultaneous rounding

The positive theorem permits every inverse pair over the given infinite
field of characteristic p. Failure already occurs with a single top slot
and no zeroth-coordinate factor in the selected monomial.
-/

noncomputable section
namespace ABCHeight.WittArc

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h j : ℕ}

def UniversalRounding (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h j : ℕ) : Prop :=
  ∀ (Q R : MP k) (z : Exp) (n m : ℕ),
    (∀ e ∈ Q.support, Fits (h+1) e) →
    (∀ e ∈ Q.support, wt p e ≤ n) →
    (∀ e ∈ R.support, wt p e ≤ m) → OnInverse p Q R → z ∈ Q.support →
    (h+2)*(p^(h-j)*z h) ≤ (n-z 0%p)/p^j + (m-z 0%p)/p^j

omit [CharP k p] [Infinite k] in
lemma UniversalRounding.excludes (H : UniversalRounding k p h j) :
    ¬ FailsAt k p h j := by
  rintro ⟨Q,R,d,n,m,hfit,hn,hm,_,he,hd,_,hzero,hlt⟩
  apply hlt.not_ge
  simpa only [hzero,Nat.zero_mod,Nat.sub_zero,mul_assoc] using H Q R d n m hfit hn hm he hd

theorem sharp_rounding_iff
    (hj : 0 < j) (hle : j ≤ h) :
    UniversalRounding k p h j ↔ j ≤ p^(h-j) := by
  constructor
  · intro H
    exact le_of_not_gt fun hlt => H.excludes (sharp_rounding_fails hle hlt)
  · intro hroom Q R z n m hfit hn hm he hz
    exact sharp_power_exact hfit hn hm he hz hj hle hroom

theorem sharp_failure_iff
    (hj : 0 < j) (hle : j ≤ h) :
    FailsAt k p h j ↔ p^(h-j) < j := by
  constructor
  · intro H
    exact lt_of_not_ge fun hroom =>
      ((sharp_rounding_iff hj hle).mpr hroom).excludes H
  · exact sharp_rounding_fails hle

/-- Equality in the bound before rounding forces divisibility on both sides. -/
theorem sharp_rounding_eq {Q R : MP k} {n m : ℕ} {z : Exp}
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support)
    (hj : 0 < j) (hle : j ≤ h) (room : j ≤ p^(h-j))
    (htotal : n+m = (h+2)*(p^h*z h)+2*(z 0%p)) :
    p^j ∣ n-z 0%p ∧ p^j ∣ m-z 0%p := by
  obtain ⟨hl,hr,_⟩ := sharp_residue hQ hn hm he hz (hj.trans_le hle)
  have hc := Nat.mul_le_mul_left (p^j) (sharp_power_exact hQ hn hm he hz hj hle room)
  rw [mul_left_comm,← mul_assoc (p^j),← pow_add,Nat.add_sub_of_le hle,mul_add] at hc
  have ha := Nat.mod_add_div (n-z 0%p) (p^j)
  have hb := Nat.mod_add_div (m-z 0%p) (p^j)
  have hs : (n-z 0%p)%p^j + (m-z 0%p)%p^j ≤ 0 := by omega
  obtain ⟨hs₁,hs₂⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hs)
  exact ⟨Nat.dvd_of_mod_eq_zero hs₁,Nat.dvd_of_mod_eq_zero hs₂⟩

end ABCHeight.WittArc
