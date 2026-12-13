module

public import PascalAxis
public import ThinSlot
public import OAI.NumberTheory.ABC.Decoder.OrbitNormal

/-!
A block completion lemma. A matrix of size (s+1) is split into its last
column and its s-by-s block. Replacing the block by one in the same
hidden right coset preserves the normal form of an already normal column.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Fil
open OAI.LinearAlgebra NormalForm

variable {s : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- Column of the first factor, block of the second factor. -/
@[expose] public def fill (g d : G s R) : G s R :=
  G.ofEntry fun r => if r.j.val = s then entry g r else entry d r

public theorem entry_fill (g d : G s R) (r : Root s) :
    entry (fill g d) r = if r.j.val = s then entry g r else entry d r :=
  entry_ofEntry _ _

public theorem map_fill (f : R →+* S) (g d : G s R) :
    Unitriangular.map f (fill g d) = fill (Unitriangular.map f g) (Unitriangular.map f d) := by
  apply entry_ext
  intro r
  simp only [entry_map, entry_fill, apply_ite f]

@[expose] public def Same (g d : G s R) : Prop :=
  ∀ r : Root s, r.j.val ≠ s → entry g r = entry d r

public theorem Same.refl (g : G s R) : Same g g := fun _ _ => rfl

public theorem Same.symm {g d : G s R} (h : Same g d) : Same d g :=
  fun i r => (h i r).symm

public theorem Same.trans {g d h : G s R} (e : Same g d) (f : Same d h) : Same g h :=
  fun i r => (e i r).trans (f i r)

public theorem Same.mul {g d g' d' : G s R} (e : Same g d) (f : Same g' d') :
    Same (g * g') (d * d') := by
  intro r hr
  rw [entry_mul, entry_mul, e r hr, f r hr]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hk : (r.left k).j.val ≠ s := by
    change k.val.val ≠ s
    have := k.property.2
    omega
  rw [e _ hk, f (r.right k) hr]

public theorem same_fill (g d : G s R) : Same (fill g d) d := by
  intro r hr
  rw [entry_fill, ite_eq_right hr]

public theorem fill_eq {g d : G s R} (h : Same g d) : fill g d = g := by
  apply entry_ext
  intro r
  rw [entry_fill]
  split
  · rfl
  · exact (h _ ‹_›).symm

public theorem fill_right (g h : G s R) :
    g * fill 1 h = fill g (g * h) := by
  apply entry_ext
  intro r
  rw [entry_fill]
  split
  · rename_i hr
    rw [entry_mul, entry_fill, ite_eq_left hr, entry_one, add_zero]
    have hz (k : r.Mid) : entry (fill (1 : G s R) h) (r.right k) = 0 := by
      rw [entry_fill, ite_eq_left (show (r.right k).j.val = s from hr), entry_one]
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  · exact ((Same.refl g).mul (same_fill 1 h)) _ ‹_›

public theorem fill_congr {g g' d d' : G s R}
    (c : ∀ r : Root s, r.j.val = s → entry g r = entry g' r) (h : Same d d') :
    fill g d = fill g' d' := by
  apply entry_ext
  intro r
  rw [entry_fill, entry_fill]
  split
  · exact c _ ‹_›
  · exact h _ ‹_›

public theorem fill_same {g g' : G s R} (c : Same g g') (a : G s R) :
    fill a g = fill a g' := fill_congr (fun _ _ => rfl) c

open OAI.NumberTheory.ABC.Witt
variable {p : ℕ} [Fact p.Prime]

public theorem fill_low {g d : G s (W p s R)} (hg : IsL g) (hd : IsL d) :
    IsL (fill g d) := by
  intro r j h
  rw [entry_fill]
  split
  · exact hg _ _ h
  · exact hd _ _ h

public theorem fill_high {g d : G s (W p s R)} (hg : IsH g) (hd : IsH d) :
    IsH (fill g d) := by
  intro r
  rw [entry_fill]
  split
  · exact hg _
  · exact hd _

public theorem N_fill (g d : G s (W p s R)) (hg : IsL g) :
    N (fill g d) = fill g (N d) := by
  have he : fill g d = fill g (N d) * fill 1 (tail d) := by
    rw [fill_right]
    apply fill_congr
    · intro r hr
      rw [entry_fill, ite_eq_left hr]
    · exact (show Same d (N d * tail d) by rw [factor]; exact Same.refl _).trans
        ((same_fill g (N d)).symm.mul (Same.refl _))
  rw [he, N_unique (fill_low hg (isL_N d)) (fill_high IsH.one (isH_tail d))]

variable [CharP R p]

public theorem N_complete {g d h : G s (W p s R)} (hhi : IsH h)
    (hs : Same d (g * h)) :
    N (fill (N g) d) = N g := by
  have he : fill (N g) d = N g * fill 1 (tail g * h) := by
    rw [fill_right, ← mul_assoc, factor, fill_same hs]
  rw [he, N_unique (isL_N g) (fill_high IsH.one ((isH_tail g).mul hhi))]

end OAI.NumberTheory.ABC.Decoder.Fil
