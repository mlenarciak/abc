import InverseWittMixedPrefix

/-! # Mixed rightmost degree bounds, with arbitrary lower terms -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset TopTerm Mesh
variable {k : Type*} [Field k] {p h j n m : ℕ} {a b d : Exp} {Q R : MP k}

lemma visible_high (hp : 0 < p) (H : Dominates p (high j a)) (B : Bound a Q)
    (hz : high j a ∈ Q.support) : Visible p Q (high j a) := by
  unfold Visible
  rw [sum_eq_single_of_mem (high j a) (mem_filter.mpr ⟨hz,rfl,rfl⟩)]
  · exact MvPolynomial.mem_support_iff.mp hz
  · intro e he he'
    obtain ⟨he,hw,ha⟩ := mem_filter.mp he
    have hl := high_weight hp (B e he) hw.le
    have := H e (lt_of_le_of_ne hl (toColex.injective.ne he')) hw.le
    omega

variable [Fact p.Prime] [Infinite k] [CharP k p]

/-- Every initial segment of the highest tuple is eligible, with the
remaining, lower variables allowed to appear without any restrictions. -/
theorem prefix_bound (hQ : Box (h+1) p n Q) (hR : Box (h+1) p m R)
    (he : OnInverse p Q R) (B : Bound a Q) (ha : a ∈ Q.support)
    (hj : j ≤ h+1) (H : Cuts p (high j a)) :
    let z := high j a
    wt p z ≤ n ∧ wt p z ≤ m ∧ wt p z + energy p z ≤ n+m := by
  let z := high j a
  have hp := (Fact.out : p.Prime).pos
  have hf : ∀ t ∈ Q.support, Fits (h+1) t := fun _ ht => (hQ _ ht).1
  obtain ⟨D,hD⟩ := act_detects B ha hj hf
  obtain ⟨E,hE⟩ := inverse_move D
  have hQ' := act_box hQ D
  have hR' := act_box hR E
  have he' := act_inverse hQ hR he hE
  have hB := B.action hf D
  have hv := visible_high hp H.dominates hB hD
  obtain ⟨e,hl,ha',_,hn',hm',hc⟩ :=
    witness (h:=h) (n:=n) (m:=m)
      (fun _ ht => (hQ' _ ht).1) (fun _ ht => (hQ' _ ht).2)
      (fun _ ht => (hR' _ ht).2) he' hB hD hv
  have hw : wt p z ≤ wt p e := by
    by_contra! hbad
    have hne : e ≠ z := fun heq => ne_of_lt hbad (congrArg (wt p) heq)
    have hl' := high_weight hp hl hbad.le
    exact not_lt_of_ge ha' (H.dominates e (lt_of_le_of_ne hl' (toColex.injective.ne hne)) hbad.le)
  exact ⟨hw.trans hn',hw.trans hm',(Nat.add_le_add hw ha').trans hc⟩

omit [Fact p.Prime] in
lemma below_high_zero {i : ℕ} (a : Exp) (hi : i ≤ j) :
    belowWt p i (high j a) = 0 := by
  rw [belowWt]
  refine sum_eq_zero fun t _ => ?_
  split
  · rw [high_zero _ _ _ (by omega),mul_zero]
  · rfl

omit [Fact p.Prime] in
lemma wt_price_pair (p : ℕ) (hf : Fits (j+1+1) a) :
    wt p (high j a) = p^(j+1)*a (j+1) + p^j*a j ∧
    energy p (high j a) = (j+2)*(p^(j+1)*a (j+1)) + (j+1)*(p^j*a j) := by
  have he : high j a = Finsupp.single (j+1) (a (j+1)) + Finsupp.single j (a j) := by
    ext i
    by_cases ht : i = j+1
    · subst i
      simp [high]
    by_cases hi : i = j
    · subst i
      simp [high]
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne ht,Finsupp.single_eq_of_ne hi,zero_add]
    rcases lt_or_ge i j with hl|hl
    · exact high_zero _ _ _ hl
    · rw [high_at _ _ _ hl,fits_zero hf (by omega)]
  rw [he,wt_add,weight_single,weight_single,energy_add,energy_single,energy_single]
  exact ⟨rfl,rfl⟩

/-- Two highest slots are always controlled, with all other terms free. -/
theorem pair (hQ : Box (j+1+1) p n Q) (hR : Box (j+1+1) p m R)
    (he : OnInverse p Q R) (B : Bound a Q) (ha : a ∈ Q.support) :
    let u := p^(j+1)*a (j+1)
    let v := p^j*a j
    u+v ≤ n ∧ u+v ≤ m ∧ (j+3)*u + (j+2)*v ≤ n+m := by
  have hp := (Fact.out : p.Prime).pos
  have hf := (hQ _ ha).1
  have H := cuts_of_subcritical (high_fits j hf) (p:=p) (fun i hi => by
    rw [below_high_zero a (show i ≤ j by omega)]
    exact pow_pos hp _)
  have hc := prefix_bound hQ hR he B ha (by omega) H
  obtain ⟨hw,he'⟩ := wt_price_pair p hf
  dsimp only at hc ⊢
  rw [hw,he'] at hc
  rw [Nat.succ_mul (j+2),Nat.succ_mul (j+1) (p^j*a j)]
  omega

omit [Fact p.Prime] in
lemma high_triple (hf : Fits (j+2+1) a) :
    high j a = triple j (a (j+2)) (a (j+1)) (a j) := by
  ext i
  by_cases ht : i = j+2
  · subst i
    simp [high,triple]
  by_cases hu : i = j+1
  · subst i
    simp [high,triple]
  by_cases hi : i = j
  · subst i
    simp [high,triple]
  rw [triple,Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne ht,
    Finsupp.single_eq_of_ne hu,Finsupp.single_eq_of_ne hi,zero_add,zero_add]
  rcases lt_or_ge i j with hl|hl
  · exact high_zero _ _ _ hl
  · rw [high_at _ _ _ hl,fits_zero hf (by omega)]

/-- The three rightmost slots are controlled when the third exponent is below p². -/
theorem three (hQ : Box (j+2+1) p n Q) (hR : Box (j+2+1) p m R)
    (he : OnInverse p Q R) (B : Bound a Q) (ha : a ∈ Q.support)
    (hc : a j < p^2) :
    let u := p^(j+2)*a (j+2)
    let v := p^(j+1)*a (j+1)
    let w := p^j*a j
    u+v+w ≤ n ∧ u+v+w ≤ m ∧ (j+4)*u + (j+3)*v + (j+2)*w ≤ n+m := by
  have ht := high_triple (hQ _ ha).1
  have H : Cuts p (high j a) := by
    rw [ht]
    exact triple_cuts (Fact.out : p.Prime).pos hc
  have hh := prefix_bound hQ hR he B ha (by omega) H
  dsimp only at hh ⊢
  rw [ht,triple,wt_add,wt_add,weight_single,weight_single,weight_single,
    energy_add,energy_add,energy_single,energy_single,energy_single] at hh
  rw [show j+2+1=j+3 by omega,show j+1+1=j+2 by omega] at hh
  rw [Nat.succ_mul (j+3),Nat.succ_mul (j+2) (p^(j+1)*a (j+1)),Nat.succ_mul (j+1) (p^j*a j)]
  omega

end ABCHeight.InverseWitt.Mixed
