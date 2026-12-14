import InverseWittMixedReversal

/-! # Exact three-slot classification and general obstruction by energy collision -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset MvPolynomial Mesh
variable {k : Type*} [Field k] {p L j n m : ℕ} {a b d : Exp} {Q R : MP k}

lemma fits_colex (hf : Fits L a) (H : toColex b < toColex a) : Fits L b := by
  obtain ⟨j,hj,h⟩ := Finsupp.Colex.lt_iff.mp H
  change b j < a j at h
  have ht := hf j (Finsupp.mem_support_iff.mpr (by omega))
  intro i hi
  by_contra hn
  have he : b i = a i := hj i (by omega)
  exact Finsupp.mem_support_iff.mp hi (he.trans (fits_zero hf (by omega)))

lemma energy_pos (hp : 0 < p) (H : toColex b < toColex a) : 0 < energy p a := by
  obtain ⟨j,_,h⟩ := Finsupp.Colex.lt_iff.mp H
  change b j < a j at h
  have ht : j ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [energy,Finsupp.sum]
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos j.succ_pos (pow_pos hp _)) (by omega : 0 < a j))
    (single_le_sum (f:=fun i => (i+1)*p^i*a i) (fun _ _ => Nat.zero_le _) ht)

lemma Bound.sub (H : Bound a Q) (G : Bound a R) : Bound a (Q-R) := by
  intro e he
  by_cases h : e ∈ Q.support
  · exact H _ h
  apply G
  by_contra ht
  rw [mem_support_iff] at he
  exact he (by simp [notMem_support_iff.mp h,notMem_support_iff.mp ht])

lemma monomial_bound {a b : Exp} (h : toColex b ≤ toColex a) :
    Bound a (monomial b (1:k)) := by
  intro d hd
  rw [mem_singleton.mp (support_monomial_subset hd)]
  exact h

def Collision (p : ℕ) (a : Exp) : Prop :=
  ∃ b : Exp, toColex b < toColex a ∧ wt p b ≤ wt p a ∧ energy p b = energy p a

lemma Collision.add (H : Collision p a) (d : Exp) : Collision p (a+d) := by
  obtain ⟨b,hb,hw,ha⟩ := H
  refine ⟨b+d,add_lt_add_left hb (toColex d),?_,?_⟩
  · rw [wt_add,wt_add]
    omega
  · rw [energy_add,energy_add,ha]

lemma triple_collision {b c r : ℕ} (p j : ℕ) (hb : 0 < b) (hr : p^2 ≤ r) :
    Collision p (triple j b c r) := by
  obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨R,hR⟩ := Nat.exists_eq_add_of_le hr
  subst b r
  refine ⟨triple j B (c+2*p) R,?_,?_,?_⟩
  · apply Finsupp.Colex.lt_iff.mpr
    refine ⟨j+2,?_,?_⟩
    · intro t ht
      change triple _ _ _ _ t = triple _ _ _ _ t
      rw [fits_zero (triple_fits _ _ _ _) ht,fits_zero (triple_fits _ _ _ _) ht]
    · change triple _ _ _ _ (j+2) < triple _ _ _ _ (j+2)
      simp [triple]
  · simp only [triple,wt_add,weight_single,pow_add,pow_one]
    exact le_of_eq (by ring)
  · simp only [triple,energy_add,energy_single,pow_add,pow_one]
    ring

variable [Fact p.Prime] [Infinite k] [CharP k p]

/-- Every energy collision has a two-term witness. -/
theorem collision_witness (hf : Fits L a) (hl : toColex b < toColex a)
    (hw : wt p b ≤ wt p a) (he : energy p b = energy p a) :
    let Q := monomial a (1:k) - monomial b 1
    Bound a Q ∧ a ∈ Q.support ∧ Box L p (wt p a) Q ∧
    ∃ R : MP k, Box L p (energy p a - 1) R ∧ OnInverse p Q R := by
  have hb := fits_colex hf hl
  obtain ⟨P,hP,hE,hD⟩ := opposite_monomial (k:=k) p hf
  obtain ⟨R,hR,hF,hG⟩ := opposite_monomial (k:=k) p hb
  rw [he] at hR hG
  have hpos := energy_pos (Fact.out : p.Prime).pos hl
  have hne : a ≠ b := fun heq => hl.ne (congrArg toColex heq.symm)
  refine ⟨(monomial_bound le_rfl).sub (monomial_bound hl.le),?_,
    (mono_box p hf 1).sub ((mono_box p hb 1).mono hw),P-R,?_,?_⟩
  · rw [mem_support_iff]
    simp [coeff_monomial,hne.symm]
  · exact fun _ ht => ⟨((hP.sub hR) _ ht).1,hD.drop hG hpos _ ht⟩
  · intro Z T ht
    rw [map_sub,map_sub,hE Z T ht,hF Z T ht]

/-- Universality is relative to all chart pairs over the specified field. -/
def Universal (k : Type*) [Field k] (p L : ℕ) [Fact p.Prime] (a : Exp) : Prop :=
  ∀ (Q R : MP k) (n m : ℕ), Box L p n Q → Box L p m R → OnInverse p Q R →
    Bound a Q → a ∈ Q.support →
    wt p a ≤ n ∧ wt p a ≤ m ∧ wt p a + energy p a ≤ n+m

theorem universal_of_cuts (h : ℕ) (H : Cuts p a) : Universal k p (h+1) a := by
  intro Q R n m hQ hR he B ha
  exact leading (h:=h) (fun _ ht => (hQ _ ht).1) (fun _ ht => (hQ _ ht).2)
    (fun _ ht => (hR _ ht).2) he B ha H.dominates

theorem not_universal_of_collision (hf : Fits L a) (H : Collision p a) :
    ¬ Universal k p L a := by
  obtain ⟨b,hl,hw,he⟩ := H
  obtain ⟨B,ha,hQ,R,hR,hE⟩ := collision_witness (k:=k) hf hl hw he
  intro hu
  have hh := (hu _ R _ _ hQ hR hE B ha).2.2
  have := energy_pos (Fact.out : p.Prime).pos hl
  omega

/-- At three consecutive slots the criterion is sharp over every infinite
field of characteristic p, including p=2, with no restriction on the top pair. -/
theorem triple_universal_iff {b c r : ℕ} (hb : 0 < b) :
    Universal k p (j+2+1) (triple j b c r) ↔ r < p^2 := by
  constructor
  · intro H
    by_contra! h
    exact not_universal_of_collision (triple_fits _ _ _ _) (triple_collision p j hb h) H
  · exact fun hr => universal_of_cuts _ (triple_cuts (Fact.out : p.Prime).pos hr)

end ABCHeight.InverseWitt.Mixed

/-! # Kernel axiom reports for the mixed theorem -/

#print axioms ABCHeight.InverseWitt.Mixed.witness
#print axioms ABCHeight.InverseWitt.Mixed.leading
#print axioms ABCHeight.InverseWitt.Mixed.dominance_iff_cuts
#print axioms ABCHeight.InverseWitt.Mixed.cuts_iff_carries
#print axioms ABCHeight.InverseWitt.Mixed.act_detects
#print axioms ABCHeight.InverseWitt.Mixed.prefix_bound
#print axioms ABCHeight.InverseWitt.Mixed.pair
#print axioms ABCHeight.InverseWitt.Mixed.three
#print axioms ABCHeight.InverseWitt.Mixed.collision_witness
#print axioms ABCHeight.InverseWitt.Mixed.not_universal_of_collision
#print axioms ABCHeight.InverseWitt.Mixed.triple_universal_iff
