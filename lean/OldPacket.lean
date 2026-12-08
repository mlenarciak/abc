import Mathlib.Tactic

namespace OldPacket

/-- A normalized Fourier coefficient can detect integrality just on the
projected line, even when twisting forgets other coefficients. -/
theorem descending_on_image {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (p : A → A) (q : B → B) (L : AddSubgroup A) (L' : AddSubgroup B)
    (maps : ∀ x ∈ L, i x ∈ L') (comm : ∀ x, q (i x) = i (p x))
    (k : ℕ) (detects : ∀ x, i (k • p x) ∈ L' → k • p x ∈ L)
    (upper : ∀ y ∈ L', k • q y ∈ L') : ∀ x ∈ L, k • p x ∈ L := by
  intro x hx
  apply detects x
  rw [map_nsmul, ← comm]
  exact upper _ (maps x hx)

/-- Every scalar clearing a compatible projector on an integral lattice
also clears the original projector when the inclusion reflects integrality. -/
theorem descending_clearer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (p : A → A) (q : B → B) (L : AddSubgroup A) (L' : AddSubgroup B)
    (integral : ∀ x, i x ∈ L' ↔ x ∈ L) (comm : ∀ x, q (i x) = i (p x))
    (k : ℕ) (upper : ∀ y ∈ L', k • q y ∈ L') :
    ∀ x ∈ L, k • p x ∈ L := by
  exact descending_on_image i p q L L' (fun x hx => (integral x).mpr hx) comm k
    (fun x => (integral (k • p x)).mp) upper

/-- A twist which interchanges two projectors, preserves the integral lattice,
and detects integrality on each projected line gives the same clearing integers. -/
theorem twist_clearers_iff {A : Type*} [AddCommGroup A] (T : A →+ A)
    (p q : A → A) (L : AddSubgroup A) (maps : ∀ x ∈ L, T x ∈ L)
    (forward : ∀ x, q (T x) = T (p x)) (back : ∀ x, p (T x) = T (q x))
    (k : ℕ) (detectP : ∀ x, T (k • p x) ∈ L → k • p x ∈ L)
    (detectQ : ∀ x, T (k • q x) ∈ L → k • q x ∈ L) :
    (∀ x ∈ L, k • p x ∈ L) ↔ (∀ x ∈ L, k • q x ∈ L) :=
  ⟨descending_on_image T q p L L maps back k detectQ,
   descending_on_image T p q L L maps forward k detectP⟩

/-- The strict multiplicity threshold that forces a span to meet a packet. -/
theorem meets_of_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S W : Submodule K V)
    (large : Module.finrank K V < Module.finrank K S + Module.finrank K W) :
    S ⊓ W ≠ ⊥ := by
  intro h
  exact (not_lt_of_ge (Submodule.finrank_add_finrank_le_of_disjoint
    (disjoint_iff.mpr h))) large

/-- If the level-N forms are all repeated r times, the reciprocal of the
dimension cannot decrease relative to the fraction of the full target. -/
theorem old_fraction {d r h : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ambient : d*r ≤ h) : r/h ≤ 1/d := by
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hd hr) ambient
  apply (div_le_div_iff₀ hh hd).mpr
  linarith only [ambient, mul_comm d r]

end OldPacket

#print axioms OldPacket.descending_clearer
#print axioms OldPacket.descending_on_image
#print axioms OldPacket.meets_of_finrank
#print axioms OldPacket.twist_clearers_iff
#print axioms OldPacket.old_fraction
