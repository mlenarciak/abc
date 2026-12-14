import WittSpineTwoPlace

/-! # Congruence families where the necessary condition alone cannot close the frontier -/

namespace ABCHeight.WittArc

variable {p b h c w : ℕ} [Fact p.Prime]

lemma small_residue_failure (hc : 0 < c) (hw : 0 < w)
    (he : h*c+w=p) (hs : 2*w+3 ≤ h) :
    ¬ WindowGuard p h := by
  have hp := (Fact.out : p.Prime)
  have hh : h ≤ h*c := Nat.le_mul_of_pos_right _ hc
  have hc' : c ≤ h*c := Nat.le_mul_of_pos_left _ (by omega)
  have hp' : p ≠ 2 := by omega
  have hp2 := hp.odd_of_ne_two hp'
  obtain ⟨u,hu⟩ := hp2
  have hd : 2*u+1 = p := hu.symm
  have hr : h*c*p+w*p = p*p := by rw [← add_mul,he]
  refine two_place_failure (c := c) (u := u) (v := 0)
    (by omega) hc (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · rw [mul_zero]
    have := Nat.mul_pos hw hp.pos
    omega
  · have hs' : (2*w+2)*u ≤ (h-1)*u := Nat.mul_le_mul_right u (by omega)
    rw [add_mul] at hs'
    have hw' : w*p = w*(2*u)+w := by rw [← hd,Nat.mul_succ]
    have hwu : w*(2*u) = 2*w*u := by ring
    omega

lemma four_failure (hc : 1 < c) (he : 4*c+1=p) :
    ¬ WindowGuard p 4 := by
  have hr : 4*c*p+p = p*p := by rw [← Nat.succ_mul, Nat.succ_eq_add_one,he]
  refine two_place_failure (c := c) (u := 2*c+1) (v := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · omega
  · omega

/-- The arithmetic does not produce degree pairs. It exhibits the gap
between two finite tests for such pairs. -/
theorem obstruction_family (hb : 0 < b) (hh : 4 ≤ h) (he : h*c+1=p)
    (hc : 0 < c) (hs : 5 ≤ h ∨ 1 < c) :
    ∃ N M, LucasBounds p h b N M ∧ ¬ ScaledBudget p h b N M := by
  have hn : ¬ WindowGuard p h := by
    by_cases hw : 5 ≤ h
    · exact small_residue_failure hc (by omega) he (by omega)
    · rw [show h=4 by omega] at he ⊢
      exact four_failure (by omega) he
  rw [window_guard_iff hb] at hn
  push Not at hn
  exact hn

end ABCHeight.WittArc
