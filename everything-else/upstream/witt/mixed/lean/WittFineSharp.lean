import WittFineFour

/-! # Constructing a collision whenever either four-slot inequality fails -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Fine

variable {p r s c b : ℕ} {a : Exp}

lemma top_budget
    (H : 2*p^3 ≤ r+2*(p*s)+3*(p^2*(r/p^2))) :
    ∃ x d : ℕ, x ≤ p ∧ p^2*x+2*(p*d) ≤ r ∧ p^2 ≤ s+2*p*x+d := by
  let x := min (r/p^2) p
  have hx : x ≤ p := min_le_right _ _
  have hx' : p^2*x ≤ r :=
    (Nat.mul_le_mul_left _ (min_le_left (r/p^2) p)).trans (Nat.mul_div_le ..)
  by_cases hh : p^2 ≤ s+2*p*x
  · exact ⟨x,0,hx,by simpa using hx',by simpa using hh⟩
  have hu : x = r/p^2 := by
    refine min_eq_left (le_of_not_gt fun hs => ?_)
    have hx'' : x = p := min_eq_right hs.le
    rw [hx'',mul_assoc,← pow_two] at hh
    omega
  rw [← hu] at H
  let d := p^2 - (s + 2*p*x)
  have he : s+2*p*x+d = p^2 := Nat.add_sub_of_le (le_of_not_ge hh)
  have h := congrArg (fun t => p*t) he
  rw [mul_add,mul_add,show p*(2*p*x)=2*(p^2*x) by ring,show p*p^2=p^3 by ring] at h
  exact ⟨x,d,hx,by omega,he.symm.le⟩

lemma fail_top (hb : 0 < b)
    (H : 2*p^3 ≤ r+2*(p*s)+3*(p^2*(r/p^2))) : Collision p (quad r s c b) := by
  obtain ⟨x,d,hx,hr,hs⟩ := top_budget H
  let r' := r-(p^2*x+2*(p*d))
  let s' := s+2*p*x+d-p^2
  let c' := c+2*p-x
  let b' := b-1
  have er : r=p^2*x+2*(p*d)+r' := (Nat.add_sub_of_le hr).symm
  have es : s+2*p*x+d=p^2+s' := (Nat.add_sub_of_le hs).symm
  have ec : c+2*p=x+c' := (Nat.add_sub_of_le (by omega : x ≤ c+2*p)).symm
  have eb : b=1+b' := (Nat.add_sub_of_le hb).symm
  have hs' := congrArg (fun t => p*t) es
  have hc' := congrArg (fun t => p^2*t) ec
  have hb' := congrArg (fun t => p^3*t) eb
  rw [mul_add,mul_add,mul_add,show p*(2*p*x)=2*(p^2*x) by ring,
      show p*p^2=p^3 by ring] at hs'
  rw [mul_add,mul_add,show p^2*(2*p)=2*p^3 by ring] at hc'
  rw [mul_add,mul_one] at hb'
  refine ⟨quad r' s' c' b',?_,?_,?_⟩
  · apply Finsupp.Colex.lt_iff.mpr
    refine ⟨3,?_,?_⟩
    · intro t ht
      change quad _ _ _ _ t = quad _ _ _ _ t
      rw [fits_zero (quad_fits _ _ _ _) ht,fits_zero (quad_fits _ _ _ _) ht]
    · change quad _ _ _ _ 3 < quad _ _ _ _ 3
      simp only [quad,triple,Finsupp.add_apply,Finsupp.single_apply]
      split_ifs <;> omega
  · rw [quad_wt,quad_wt]
    omega
  · rw [quad_A,quad_A]
    omega

lemma fails_collide (ha : Fits 4 a) (H : ¬ Test4 p a) :
    Collision p a := by
  unfold Test4 at H
  rcases not_and_or.mp H with h|h
  · push Not at h
    have hc := (triple_collision (c:=a 1) p 0 (Nat.pos_of_ne_zero h.1) h.2).add
      (Finsupp.single 3 (a 3))
    have ht : a = triple 0 (a 2) (a 1) (a 0) + Finsupp.single 3 (a 3) := by
      conv_lhs => rw [eq_quad ha]
      unfold quad triple
      simp only [Nat.zero_add,show 1+2=3 by decide,show 1+1=2 by decide]
      ac_rfl
    exact ht.symm ▸ hc
  · push Not at h
    have hh := fail_top (c:=a 2) (Nat.pos_of_ne_zero h.1) h.2
    exact (eq_quad ha).symm ▸ hh

variable {k : Type*} [Field k] [Infinite k] [Fact p.Prime] [CharP k p]

theorem four_iff (ha : Fits 4 a) : Universal k p 4 a ↔ Test4 p a := by
  refine ⟨fun h => ?_,fun h => Test4.universal h ha⟩
  by_contra ht
  exact not_universal_of_collision ha (fails_collide ha ht) h

theorem four_no_collision (ha : Fits 4 a) : Universal k p 4 a ↔ ¬ Collision p a := by
  refine ⟨fun h hc => not_universal_of_collision ha hc h,fun hc => ?_⟩
  apply (four_iff ha).mpr
  exact of_not_not fun h => hc (fails_collide ha h)

end ABCHeight.InverseWitt.Mixed.Fine

/-! # Kernel axiom reports for the second residue and four-slot theorem -/

#print axioms ABCHeight.InverseWitt.Mixed.Fine.extra_B
#print axioms ABCHeight.InverseWitt.Mixed.Fine.tone_B
#print axioms ABCHeight.InverseWitt.Mixed.Fine.chart_selectA
#print axioms ABCHeight.InverseWitt.Mixed.Fine.opposite_select
#print axioms ABCHeight.InverseWitt.Mixed.Fine.witness_mod_sq
#print axioms ABCHeight.InverseWitt.Mixed.Fine.Test4.strict
#print axioms ABCHeight.InverseWitt.Mixed.Fine.Test4.universal
#print axioms ABCHeight.InverseWitt.Mixed.Fine.fails_collide
#print axioms ABCHeight.InverseWitt.Mixed.Fine.four_iff
#print axioms ABCHeight.InverseWitt.Mixed.Fine.four_no_collision
