import TriangleExceptions

/-!
# Exactly seven failures in the indicated class up to height 1398100

Only the exponents 0 through 10 are inspected. The argument does not
enumerate all triangles with height below the cutoff.
-/

namespace SharpTriangle

open Carrier (L)

def Five (m n : ℕ) : Prop :=
  ∃ j : Fin 6, ∀ i : Fin 6, i ≠ j → Squarefree (L m n i)

def Listed (m n : ℕ) : Prop :=
  (m = 2 ∧ n = 1) ∨ (m = 1 ∧
    (n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 10 ∨ n = 21 ∨ n = 42))

variable {m n : ℕ}

private theorem from_list (h : Listed m n) :
    Five m n ∧ W m n ≤ 1398100 ∧ Candidates m n := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl, (rfl|rfl|rfl|rfl|rfl|rfl)⟩
  · exact ⟨⟨3,by decide +kernel⟩,by decide,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨5,by decide +kernel⟩,by decide,Or.inr ⟨rfl,2,by decide⟩⟩
  · exact ⟨⟨4,by decide +kernel⟩,by decide,Or.inr ⟨rfl,3,by decide⟩⟩
  · exact ⟨⟨5,by decide +kernel⟩,by decide,Or.inr ⟨rfl,4,by decide⟩⟩
  · exact ⟨⟨4,by decide +kernel⟩,by decide,Or.inr ⟨rfl,5,by decide⟩⟩
  · exact ⟨⟨5,by decide +kernel⟩,by decide,Or.inr ⟨rfl,6,by decide⟩⟩
  · exact ⟨⟨4,by decide +kernel⟩,by decide,Or.inr ⟨rfl,7,by decide⟩⟩

private theorem to_list (hn : 0 < n) (ha : Allowed m n) (ht : W m n ≤ 1398100)
    (cand : Candidates m n) : Listed m n := by
  rcases cand with e | ⟨rfl,k,h⟩
  · exact Or.inl e
  have hw := height 1 n
  rw [divisor (Nat.coprime_one_left n), if_neg (by decide : ¬3 ∣ 1)] at hw
  have hn' : n ≤ 681 := by
    by_contra! hbig
    have hu := Nat.mul_le_mul (by omega : 683 ≤ 1+n) (by omega : 2047 ≤ 1+3*n)
    omega
  have hk : k ≤ 10 := by
    by_contra! hb
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ k)
    omega
  have e85 : n ≠ 85 := by
    rintro rfl
    exact (by unfold Allowed; decide +kernel : ¬Allowed 1 85) ha
  have e170 : n ≠ 170 := by
    rintro rfl
    exact (by unfold Allowed; decide +kernel : ¬Allowed 1 170) ha
  have e341 : n ≠ 341 := by
    rintro rfl
    exact (by unfold Allowed; decide +kernel : ¬Allowed 1 341) ha
  unfold Listed
  interval_cases k <;> norm_num at h <;> omega

/-- The classification also gives the seven triangles in the larger class. -/
theorem census (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    (Allowed m n ∧ W m n ≤ 1398100 ∧ Miss m n) ↔ Listed m n := by
  constructor
  · rintro ⟨ha,ht,he⟩
    exact to_list hn ha ht ((classification hm hn hc ha).mp he)
  · intro h
    obtain ⟨⟨j,hj⟩, ht, he⟩ := from_list h
    exact ⟨one_allowed j hj,ht,of_candidates hm hn hc he⟩

/-- The original one-unrestricted-factor census, in coprime parameters. -/
theorem census_five (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    (Five m n ∧ W m n ≤ 1398100 ∧ Miss m n) ↔ Listed m n := by
  constructor
  · rintro ⟨⟨j,hj⟩,ht,he⟩
    exact (census hm hn hc).mp ⟨one_allowed j hj,ht,he⟩
  · intro h
    obtain ⟨hf,ht,he⟩ := from_list h
    exact ⟨hf,ht,of_candidates hm hn hc he⟩

/-- The upper limit of the seven-pair range cannot be increased by one. -/
theorem first_beyond :
    Five 1 682 ∧ W 1 682 = 1398101 ∧ Miss 1 682 := by
  refine ⟨⟨4,?_⟩,by decide,of_candidates (by decide) (by decide) (by decide)
    (Or.inr ⟨rfl,11,by decide⟩)⟩
  decide +kernel

end SharpTriangle
#print axioms SharpTriangle.first_beyond

#print axioms SharpTriangle.census
#print axioms SharpTriangle.census_five
