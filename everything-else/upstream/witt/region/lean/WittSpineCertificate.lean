import WittSpineThreshold

/-! # A guard certificate using one number per place -/

namespace ABCHeight.WittArc.Spine

variable {p b d h U x y a N M X : ℕ} [Fact p.Prime]

def PlaceCheck (p h U d X : ℕ) : Prop :=
  let q := p^d
  let a := q*(U/q)
  p^(d+1) ∣ a ∨
    0 < X ∧ X ≤ q ∧
    lowerCapacity p h (p*(a+(X-1))) < p^h+p*(X-1) ∧
    q + greedy p d X (U%q) ≤ 2*X

lemma block_locate (hv : p^d ∣ a) (hl : a ≤ U) (hu : U < a+p^d) :
    p^d*(U/p^d) = a ∧ U%p^d = U-a := by
  have hp := (Fact.out : p.Prime)
  have he : U-a < p^d := by omega
  obtain ⟨w,rfl⟩ := hv
  conv =>
    lhs
    lhs
    rhs
    lhs
    rw [← Nat.sub_add_cancel hl]
  rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos _),Nat.div_eq_of_lt he,zero_add]
  refine ⟨rfl,?_⟩
  conv => lhs; lhs; rw [← Nat.sub_add_cancel hl]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he]

lemma Threshold.guard (H : Threshold p h U)
    (test : ∀ d, d+1 ≤ h-1 → ∃ X, PlaceCheck p h U d X) : WindowGuard p h := by
  intro d hd a _ hv hn x hx z hz hu hf
  by_contra! hbad
  have hp := (Fact.out : p.Prime)
  have hU := H.at_index.mp hf
  have hU' : U < a+x := by
    by_contra! hcontra
    exact (H.at_index.mpr hcontra).not_ge ((Nat.le_add_right _ _).trans hbad)
  obtain ⟨ha,hrem⟩ := block_locate hv (show a ≤ U by omega) (by omega)
  obtain ⟨X,hX⟩ := test d hd
  unfold PlaceCheck at hX
  dsimp only at hX
  rw [ha] at hX
  obtain ⟨hpos,_,hsmall,hbig⟩ := hX.resolve_left hn
  have hh : X ≤ x := by
    by_contra! hcontra
    have := cap_step_monotone (p := p) (h := h) (a := a)
      (by omega) (show x ≤ X-1 by omega)
    omega
  have hZ := greedy_shift hz (Nat.mod_lt U (pow_pos hp.pos d)) (by omega) hh
  omega

lemma Threshold.place_of_guard (H : Threshold p h U) (W : WindowGuard p h)
    (hd : d+1 ≤ h-1) : ∃ X, PlaceCheck p h U d X := by
  have hp := (Fact.out : p.Prime)
  let a := p^d*(U/p^d)
  have hU : U%p^d+a=U := Nat.mod_add_div ..
  have hr := Nat.mod_lt U (pow_pos hp.pos d)
  have ha : a ≤ U := Nat.mul_div_le _ _
  by_cases hn : p^(d+1) ∣ a
  · exact ⟨0,Or.inl hn⟩
  have he : ∃ t, t=p^d ∨ p^h+p*t ≤ lowerCapacity p h (p*(a+t)) :=
    ⟨p^d, Or.inl rfl⟩
  let X := Nat.find he
  have hx : X=p^d ∨ p^h+p*X ≤ lowerCapacity p h (p*(a+X)) := Nat.find_spec he
  have hl : X ≤ p^d := Nat.find_min' he (Or.inl rfl)
  have hpos : 0 < X := by
    by_contra! hcontra
    have h0 : X=0 := by omega
    rw [h0,mul_zero,add_zero,add_zero] at hx
    exact hx.elim (ne_of_lt (pow_pos hp.pos d)) (H.at_index.mpr ha).not_ge
  have hs : lowerCapacity p h (p*(a+(X-1))) < p^h+p*(X-1) := by
    by_contra! hcontra
    have hh : X ≤ X-1 := Nat.find_min' he (Or.inr hcontra)
    omega
  refine ⟨X,Or.inr ⟨hpos,hl,hs,?_⟩⟩
  obtain ⟨hu,hz,_⟩ := greedy_max X hr
  by_contra! bad
  have hh : X < p^d := by omega
  have hw := W d hd _ (ha.trans_lt H.1) (dvd_mul_right _ _) hn X hh _ hz bad
    (H.at_index.mpr (by omega))
  omega

end ABCHeight.WittArc.Spine
