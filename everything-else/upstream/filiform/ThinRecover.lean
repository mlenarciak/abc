module

public import ThinCell
import all Axis
import all OAI.NumberTheory.ABC.Decoder.OrbitProof

/-!
The supplementary scalar needed to reconstitute a translated cell is
known from one digit. For an arbitrary known left mask its contribution
to that digit is subtracted before reconstructing the block.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Fil
open OAI.LinearAlgebra NormalForm OAI.NumberTheory.ABC.Witt

variable {s : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]

@[expose] public def Pascal (g : G s R) : Prop :=
  ∃ t : R, Same g (axis (pascal s) t)

public theorem Pascal.mul {g h : G s R} (hg : Pascal g) (hh : Pascal h) :
    Pascal (g * h) := by
  obtain ⟨x,hx⟩ := hg
  obtain ⟨y,hy⟩ := hh
  exact ⟨x+y, by rw [horizontal_pascal]; exact hx.mul hy⟩

@[expose] public def Allowed (r : G s ℤ) : Prop :=
  Horizontal r ∧ ∀ {K : Type} [CommRing K] (t : K), Pascal (axis r t)

public theorem Allowed.pascal (s : ℕ) : Allowed (Decoder.pascal s) :=
  ⟨horizontal_pascal _, fun t => ⟨t, Same.refl _⟩⟩

public theorem Allowed.inv {r : G s ℤ} (h : Allowed r) (z : R) :
    Pascal ((axis r z)⁻¹) := by
  have he : axis r (-z) = (axis r z)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← h.1, neg_add_cancel]
    exact Unitriangular.scale_zero _
  rw [← he]
  exact h.2 _

variable {p : ℕ} [Fact p.Prime] [Fact (2 ≤ s)] [NeZero s]

public theorem pascal_section (x : Slot s → R) :
    Pascal (sectionPt p x) := ⟨_, same_section x⟩

omit [Fact (2 ≤ s)] [NeZero s] in
public theorem recover_block {g : G s (W p s R)} {d : G s (W p s R)}
    (hs : Same d g) [CharP R p] :
    N (fill (cell p (extend (read (N g)))) d) = N g := by
  rw [fill_congr (col_read _ (isL_N g)) (Same.refl d)]
  exact N_complete IsH.one (by rw [mul_one]; exact hs)

variable [CharP R p]

public theorem N_section {g : G s (W p s R)} (hg : Pascal g) :
    N (sectionPt p (read (N g))) = N g := by
  obtain ⟨z,hz⟩ := hg
  have hr : read (N g) (mark s) = W.base z := by
    rw [read_N_mark, hz _ (key_neq s), entry_key]
  let a := W.teich (W.base z) - z
  have ha : IsH (axis (pascal s) a) := isH_axis p _ (by
    rw [show a = _ from rfl, map_sub, W.base_teich, sub_self])
  rw [sectionPt, fill_congr (col_read _ (isL_N g)) (Same.refl _), hr]
  apply N_complete ha
  have he := hz.mul (Same.refl (axis (pascal s) a))
  rw [← horizontal_pascal, show z+a = W.teich (W.base z) from add_sub_cancel ..] at he
  exact he.symm

omit [CharP R p] [Fact (2 ≤ s)] in
public theorem same_central (y : R) : Same (central s y) 1 := by
  intro r hr
  have h : Root.top s ≠ r := by
    rintro rfl
    exact hr rfl
  rw [entry_central, ite_eq_right h, entry_one]

/-- Lift the recovered column using the block belonging to a known mask. -/
private def complete (p : ℕ) [Fact p.Prime] (g : G s ℤ) (x : Slot s → R) :
    G s (W p s R) :=
  fill (cell p (extend x)) (liftZ p g *
    axis (pascal s) (W.teich (x (mark s) - ((entry g (key s) : ℤ) : R))))

omit [CharP R p] in
private theorem map_complete (f : F) (g : G s ℤ) (x : Slot s → R) :
    Unitriangular.map (W.map f) (complete p g x) =
      complete p g (fun v => f (x v)) := by
  rw [complete, map_fill, map_cell, map_extend, map_mul, map_liftZ, map_axis,
    W.map_teich, map_sub, map_intCast]
  rfl

private theorem recover_mask (g : G s ℤ) (y : W p s R) (x : Slot s → R) :
    N (complete p g (read (N (liftZ p g * central s y * sectionPt p x)))) =
      N (liftZ p g * central s y * sectionPt p x) := by
  unfold complete
  apply recover_block
  have h := same_central y (key s) (key_neq s)
  rw [entry_one] at h
  rw [read_N_mark, entry_key_mul, entry_key_mul, h, add_zero, entry_liftZ,
      same_section _ _ (key_neq s), entry_key, map_add, map_intCast, W.base_teich,
      add_sub_cancel_left]
  refine Same.symm ?_
  have h' := (Same.refl (liftZ p g : G s (W p s R))).mul (same_central y)
  rw [mul_one] at h'
  exact h'.mul (same_section x)

end OAI.NumberTheory.ABC.Decoder.Fil
