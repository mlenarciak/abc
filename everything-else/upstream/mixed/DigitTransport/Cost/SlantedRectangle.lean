/- Derived from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The tilted layout retains the output mask in the lower right packet. -/
module

public import OAI.NumberTheory.ABC.Cost.UpperDefs
public import OAI.NumberTheory.ABC.Cost.Scene
public import OAI.NumberTheory.ABC.Cost.TailCuts
import OAI.NumberTheory.ABC.Cost.UpperMatrix
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# A slanted parallelogram from two ranks

Translate the two packet sites by a common horizontal distance u. The
vertical cut then has length √(u²+t²). In return the longer packet wire
costs g-u per logarithmic unit. Including the output mask in that packet
will cancel the linear-in-u price of the output masks in the cut.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)

variable {A L M T F : Type}

private abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))

private theorem map_quad {S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t : Layout S (A × L × M × T)).map f =
      quad (f a) (f l) (f m) (f t) := by
  simp only [quad, Layout.map_prod, Layout.map_atom]

variable [Field F] [Fintype A] [Fintype L] [Fintype M] [Fintype T]
variable (R : UpperPrice F)

include R

/-- Horizontal collapse has price bounded by the hcut rank. -/
private theorem cheap_horizontal (x y : Plane) {Z : A × L × M × T → F} {h : ℝ}
    (hh : (hcut Z).rank ≤ exp h) :
    R.Cheap (quad x x y y) Z (dist y x * h) := by
  refine (R.matrix_of_rank_le y x hh).of_pull
    (fun (a, l, m, t) => ((m, t), (a, l))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.2.1 e) (r.2.2.2 e), fun e => Prod.ext (r.1 e) (r.2.1 e)⟩

/-- Vertical collapse has price bounded by the vcut rank. -/
private theorem cheap_vertical (x y : Plane) {Z : A × L × M × T → F} {v : ℝ}
    (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad x y y x) Z (dist y x * v) := by
  refine (R.matrix_of_rank_le y x hv).of_pull
    (fun (a, l, m, t) => ((l, m), (a, t))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.1 e) (r.2.2.1 e), fun e => Prod.ext (r.1 e) (r.2.2.2 e)⟩

/-- Midpoint step on a parallelogram. -/
private theorem cheap_mid (s : Scene) (u : ℝ) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad (pt u 0) s.L s.M (pt (1 + u) 0)) Z (h + Real.sqrt (u ^ 2 + s.t ^ 2) * v + log 2) := by
  let layout : Layout (ℝ × ℝ) (A × L × M × T) :=
    quad (0, 0) (0, 1) (1, 1) (1, 0)
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2 * z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt (2 * u * (1 - z.2)) (2 * s.t * z.2)
  have dx : dist (pt 2 0) (pt 0 0) = 2 := by
    rw [dist_comm, Scene.dist_pt]
    simp
  have dy : dist (pt 0 (2 * s.t)) (pt (2 * u) 0) =
      2 * Real.sqrt (u ^ 2 + s.t ^ 2) := by
    rw [Scene.dist_pt, show (2 * u - 0) ^ 2 + (0 - 2 * s.t) ^ 2 =
        2 ^ 2 * (u ^ 2 + s.t ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have horiz_layout : layout.map horizontal =
      quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0) := by
    simp only [layout, map_quad, horizontal, mul_zero, mul_one]
  have horiz : R.Cheap (layout.map horizontal) Z (2 * h) := by
    simpa only [horiz_layout, dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2 * Real.sqrt (u ^ 2 + s.t ^ 2) * v) := by
    simpa only [layout, map_quad, vertical, sub_self, sub_zero, mul_zero, mul_one, dy] using
      cheap_vertical R (pt (2 * u) 0) (pt 0 (2 * s.t)) hv
  let sites : Finset Plane := {pt 2 0, pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites : Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2 := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2 : ℝ)⁻¹ • vertical + (2 : ℝ)⁻¹ • horizontal) (x, y) = pt (x + u * (1 - y)) (s.t * y) := by
    ext i
    fin_cases i <;> simp [horizontal, vertical, Scene.pt] <;> ring
  rw [width] at middle
  simp only [layout, map_quad, point, sub_zero, sub_self, mul_zero, mul_one, add_zero,
    zero_add] at middle
  exact middle.mono (by linarith only)

private theorem move {a l m t : Plane} (a' t' : Plane) {Z : A × L × M × T → F} {b : ℝ}
    (hc : R.Cheap (quad a l m t) Z b) :
    R.Cheap (quad a' l m t') Z
      (b + (dist a a' * log (Nat.card A) + dist t t' * log (Nat.card T))) := by
  -- Tensor with wires a-a' and t-t'; sum the shared packet indices at
  -- their old positions, exposing them at the outer ends of the wires.
  refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
    ((Layout.atom a A).prod (.atom t T))
    (fun ((i', x, y, j'), (i, j)) => ((i, x, y, j), (i, i'), (j, j'))) (fun _ => 1)
    ?_ (Layout.pure_const ..) ?_
  · intro _ _ _ h
    exact ⟨⟨h.2.1, h.1.2.1, h.1.2.2.1, h.2.2⟩, ⟨h.2.1, h.1.1⟩, h.2.2, h.1.2.2.2⟩
  · rintro ⟨i, x, y, j⟩
    classical
    simp [Fintype.sum_prod_type, OAI.NumberTheory.Transcendence.Tensor.wire]

/-- Parallelogram inequality including outward motions along the bottom row. -/
public theorem cheap_slanted (s : Scene) {u : ℝ} (hu : 0 ≤ u) (hug : u ≤ s.g) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap
      ((Layout.atom s.A A).prod
        ((Layout.atom s.L L).prod ((Layout.atom s.M M).prod (.atom s.T T))))
      Z (h + Real.sqrt (u ^ 2 + s.t ^ 2) * v + log 2 +
        ((1 + u) * log (Fintype.card A) + (s.g - u) * log (Fintype.card T))) := by
  have hc := cheap_mid R s u mid hw hn hh hv
  have dl : dist (pt u 0) s.A = 1 + u := by
    rw [dist_comm, Scene.A, Scene.dist_pt, sub_self, zero_pow (by decide : 2 ≠ 0),
      add_zero, show u - -1 = 1 + u by ring, Real.sqrt_sq (by positivity)]
  have dr : dist (pt (1 + u) 0) s.T = s.g - u := by
    rw [Scene.T, Scene.dist_pt, sub_self, zero_pow (by decide : 2 ≠ 0),
      add_zero, show 1 + s.g - (1 + u) = s.g - u by ring, Real.sqrt_sq (sub_nonneg.mpr hug)]
  simpa only [dl, dr, Nat.card_eq_fintype_card] using move R s.A s.T hc

end OAI.NumberTheory.ABC.Cost.UpperPrice
