module

public import ThinBlock
import all Axis

/-!
Project the exposed coordinates to the final column and one scalar.
A canonical representative has the Pascal block of that scalar.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Fil
open OAI.LinearAlgebra NormalForm OAI.NumberTheory.ABC.Witt

variable {s : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]

@[expose] public def Slot.old (v : Slot s) : Decoder.Slot s := ⟨v.root,v.idx,v.lt⟩

@[expose] public def extend (x : Slot s → R) (v : Decoder.Slot s) : R :=
  if h : v.root.j.val = s ∨ v.root.i.val + 2 = s then x ⟨v.root,v.idx,v.lt,h⟩ else 0

public theorem map_extend (f : F) (x : Slot s → R) :
    (fun v => f (extend x v)) = extend (fun v => f (x v)) := by
  funext v
  unfold extend
  split
  · rfl
  · exact map_zero f

@[simp] public theorem extend_old (x : Slot s → R) (v : Slot s) :
    extend x v.old = x v := by unfold extend Slot.old; simp only [v.active, ↓reduceDIte]

variable {p : ℕ} [Fact p.Prime]

@[expose] public def read (g : G s (W p s R)) (v : Slot s) : R := coords g v.old

public theorem map_read (f : F) (g : G s (W p s R)) (v : Slot s) :
    f (read g v) = read (Unitriangular.map (W.map f) g) v :=
  map_coords f g v.old

public theorem col_read (g : G s (W p s R)) (hg : IsL g)
    (r : Root s) (hr : r.j.val = s) :
    entry (cell p (extend (read g))) r = entry g r := by
  apply W.ext
  intro j
  rw [slot_cell]
  split
  · rename_i h
    rw [extend, dite_eq_left (show r.j.val = s ∨ r.i.val + 2 = s from Or.inl hr)]
    rfl
  · exact (hg _ _ (by omega)).symm

variable [Fact (2 ≤ s)] [NeZero s]

@[expose] public def key (s : ℕ) [Fact (2 ≤ s)] : Root s :=
  Root.simple ⟨s-2, by have := Fact.out (p := 2 ≤ s); omega⟩

@[simp] public theorem key_step (s : ℕ) [Fact (2 ≤ s)] :
    (key s).step = 1 := Root.step_simple _

public theorem key_neq (s : ℕ) [Fact (2 ≤ s)] :
    (key s).j.val ≠ s := by
  change s-2+1 ≠ s
  have := Fact.out (p := 2 ≤ s)
  omega

@[expose] public def mark (s : ℕ) [Fact (2 ≤ s)] [NeZero s] : Slot s :=
  ⟨key s, 0, by simp, Or.inr (by
    change s - 2 + 2 = s
    exact Nat.sub_add_cancel (Fact.out (p := 2 ≤ s)))⟩

omit [NeZero s] in
public theorem entry_key (s : ℕ) [Fact (2 ≤ s)] (t : R) :
    entry (axis (pascal s) t) (key s) = t := by
  unfold entry
  rw [pascal_apply _ (key s).lt.le]
  change t^(key s).step * ((s-1-(s-2)).choose (key s).step : R) = t
  have := Fact.out (p := 2 ≤ s)
  rw [key_step, show s-1-(s-2)=1 by omega]
  simp

omit [NeZero s] in
public theorem entry_key_mul (g h : G s R) :
    entry (g * h) (key s) = entry g (key s) + entry h (key s) := by
  rw [entry_mul]
  have : IsEmpty (key s).Mid := ⟨by
    intro k
    have := (key s).step_add k
    have := ((key s).left k).step_pos
    have := ((key s).right k).step_pos
    have := key_step s
    omega⟩
  simp

public theorem read_mark (g : G s (W p s R)) :
    read g (mark s) = W.base (entry g (key s)) := by
  rw [W.base_apply]
  rfl

public theorem read_N_mark (g : G s (W p s R)) :
    read (N g) (mark s) = W.base (entry g (key s)) := by
  have hh : W.base (entry (tail g) (key s)) = 0 := by
    have h := isH_tail g (key s)
    rw [key_step] at h
    exact W.starts_one_iff.mp h
  have he := entry_key_mul (N g) (tail g)
  rw [factor] at he
  rw [read_mark, he, map_add, hh, add_zero]

@[expose] public def sectionPt (p : ℕ) [Fact p.Prime] (x : Slot s → R) :
    G s (W p s R) :=
  fill (cell p (extend x)) (axis (pascal s) (W.teich (x (mark s))))

public theorem same_section (x : Slot s → R) :
    Same (sectionPt p x) (axis (pascal s) (W.teich (x (mark s)))) :=
  same_fill _ _

public theorem map_section (f : F) (x : Slot s → R) :
    Unitriangular.map (W.map f) (sectionPt p x) =
      sectionPt p (fun v => f (x v)) := by
  rw [sectionPt, map_fill, map_cell, map_axis, W.map_teich, map_extend]
  rfl

public theorem read_section (x : Slot s → R) :
    read (N (sectionPt p x)) = x := by
  funext v
  by_cases hv : v.root.j.val = s
  · rw [sectionPt, N_fill _ _ (isL_cell _)]
    change (entry (_ : G s (W p s R)) v.root).slot v.idx = _
    rw [entry_fill, ite_eq_left hv, slot_cell, dite_eq_left v.lt]
    exact extend_old x v
  · have ha := v.active.resolve_left hv
    have hv' : v = mark s := by
      have h := v.lt
      have hr := v.root.lt
      unfold Root.step at h
      apply Slot.ext
      · apply Root.ext
        · apply Fin.ext
          change v.root.i.val = s-2
          omega
        · apply Fin.ext
          change v.root.j.val = s-2+1
          omega
      · apply Fin.ext
        change v.idx.val = 0
        omega
    rw [hv', read_N_mark, same_section _ _ (key_neq s), entry_key, W.base_teich]

end OAI.NumberTheory.ABC.Decoder.Fil
