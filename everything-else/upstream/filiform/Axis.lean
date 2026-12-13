module

/- Adapted from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   The new argument replaces simple roots in OrbitProof.lean and
   PacketLine.lean by arbitrary integral homogeneous one-parameter
   subgroups. The same choice of orbit handles all of them at once. -/

public import OAI.NumberTheory.ABC.Decoder.PacketLine
public import OAI.NumberTheory.ABC.Decoder.OrbitProof
import all OAI.NumberTheory.ABC.Decoder.PacketLine
import all OAI.NumberTheory.ABC.Decoder.OrbitProof

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt

variable {s : ℕ}

/-- The homogeneous curve attached to an integral direction. -/
@[expose] public def axis (r : G s ℤ) {R : Type} [CommRing R] (x : R) : G s R :=
  Unitriangular.scale x (Unitriangular.map (Int.castRingHom R) r)

/-- Require the dilation curve to be a group homomorphism in every
commutative ring, including rings of truncated Witt vectors. -/
@[expose] public def Horizontal (r : G s ℤ) : Prop :=
  ∀ {R : Type} [CommRing R] (x y : R), axis r (x+y) = axis r x * axis r y

namespace NormalForm
variable (p : ℕ) [Fact p.Prime] [NeZero s] (r : G s ℤ) (hr : Horizontal r)

omit [NeZero s] in
private theorem liftZ_axis {R : Type} [CommRing R] (x : ℤ) :
    liftZ p (axis r x) = axis r (x : W p s R) := by
  unfold axis liftZ
  rw [Unitriangular.map_scale, Int.coe_castRingHom]
  congr 1

omit [NeZero s] in
private theorem map_axis {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    Unitriangular.map f (axis r x) = axis r (f x) := by
  unfold axis
  rw [Unitriangular.map_scale]
  congr 1
  apply entry_ext
  intro t
  simp only [entry_map, Int.coe_castRingHom, map_intCast]

private theorem isH_axis {R : Type} [CommRing R] [CharP R p]
    {z : W p s R} (hz : W.base z = 0) : IsH (axis r z) := by
  intro t
  change W.Starts _ (z ^ t.step * _)
  exact ((W.starts_one_iff.mpr hz).pow t.step |>.mono (by simp)).mul_right _

omit [NeZero s] in
private theorem isSmall_axis {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WLow w 1 z) :
    IsSmall w (axis r z) := by
  intro t
  change WLow _ _ (z ^ t.step * _)
  refine ((hz.pow t.step).mul (WLow.any hw)).mono ?_
  simpa only [mul_one, add_zero, Nat.one_le_cast] using (Nat.succ_le_of_lt t.step_pos)

include hr
private theorem axis_change (g : G s ℤ) (x : ℤ)
    {σ : Type} {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {Δ : G s (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))}
    (hu : WLow w 1 u) (hz : W.base z = x + W.base u) :
    ∃ change : Slot s → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords (N (liftZ p g * axis r z * Δ)) v =
        aeval change (point p (g * axis r x) v) := by
  let h := axis r (z - (x + u))
  have hh : IsH h := isH_axis p r (by rw [map_sub, map_add, map_intCast, hz, sub_self])
  have hz' : axis r z = axis r (x : W p s _) * axis r u * h := by
    unfold h
    rw [← hr, ← hr, add_sub_cancel]
  let δ := axis r u * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (isSmall_axis p r hw hu).mul (hΔ.conj hw h)
  have he : liftZ p g * axis r z * Δ = liftZ p (g * axis r x) * δ * h := by
    rw [hz', map_mul, liftZ_axis]
    simp only [δ, ← mul_assoc, inv_mul_cancel_right]
  refine ⟨coords (N δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, point, map_coords, aeval_translate, cell_coords_N, N_mul_N]

/-- Use the parameter `U` to insert the simple-root entry
`t + teich (U - t)`, anchored exactly at the integer `t`. Thus we
need no separate argument about change of lift at the anchor. -/
private theorem axis_line (g : G s ℤ) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point p (g * axis r t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point p (g * axis r x) v) := by
  let z : W p s (MvPolynomial (Option (Slot s)) (ZMod p)) :=
    (t : W p s _) + W.teich (X none - C (t : ZMod p))
  refine ⟨coords (N (liftZ p g * axis r z *
    cell p (fun v => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · refine (hasDegree_liftZ p g).mul (hasDegree_scaled p r ?_)
      exact ((degree_int p t).mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X le_rfl
  · intro v
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_axis, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some,
      sub_self, map_zero, add_zero, point, translate, liftZ_axis]
  · intro x
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_axis, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some]
    refine axis_change p r hr g x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact pow_nonneg (Nat.cast_nonneg p) _
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · rw [map_add, map_intCast, W.base_teich, add_sub_cancel, W.base_teich]


end NormalForm

/-- A common realization of the orbit for all admissible directions. -/
public def axisOrbit (p s : ℕ) [Fact p.Prime] [NeZero s] : Orbit p s where
  point := NormalForm.point p
  deg g := (NormalForm.hasDegree_translate p g).onSlot
  tri := NormalForm.tri p
  center := NormalForm.center p
  line := NormalForm.line p

namespace Orbit
variable {p : ℕ} [Fact p.Prime] [NeZero s]

variable (q : ℕ) (a σ : ℝ) (g : G s ℤ) (r : G s ℤ) (t : ℤ)

private def HorizontalInterpolates (z : Ambient p s q → ZMod p) : Prop :=
  ∃ w : Ambient p s q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
    (∀ v, (w v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
      ∈ (axisOrbit p s).packetSpan q (a + σ) (g * axis r x)

private theorem axis_gen_interpolates (hr : Horizontal r) (m : Aperture p s q a) :
    HorizontalInterpolates q a σ g r t ((axisOrbit p s).gen q (g * axis r t) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := NormalForm.axis_line p r hr g t
  let M (v : Ambient p s q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p s q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*s^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    exact option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot _ i)) (hMv.aeval hd) _
  · intro v
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    apply Cartier.taylor_coeff_lower_mem
    intro d hd
    -- Compare expansion along the path at x with expansion at the
    -- mask g * axis r x after a change of increment.
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, optionEquivRight_taylor_coeff, optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot s) (ZMod p)) :
        aeval (fun j => Option.elim j (C (x : ZMod p) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval ((axisOrbit p s).point (g * axis r x)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
      rfl
    simp only [he']
    refine (axisOrbit p s).change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (d : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

public theorem horizontal_interpolate (hr : Horizontal r) (z : Ambient p s q → ZMod p)
    (hz : z ∈ (axisOrbit p s).packetSpan q a (g * axis r t)) :
    ∃ w : Ambient p s q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
      (∀ v, (w v).eval (t : ZMod p) = z v) ∧
      ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
        ∈ (axisOrbit p s).packetSpan q (a + σ) (g * axis r x) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact axis_gen_interpolates q a σ g r t hr m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)


end Orbit
end OAI.NumberTheory.ABC.Decoder
