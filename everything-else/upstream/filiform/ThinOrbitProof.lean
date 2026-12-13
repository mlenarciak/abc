module

public import ThinOrbit
import all ThinRecover
import all ThinWeights
import all Axis
import all OAI.NumberTheory.ABC.Decoder.OrbitProof

/- Adapted from OpenAI, openai/math 0a7d702,
   Decoder/OrbitProof.lean (Apache-2.0). -/

/-!
The projected orbit works for arbitrary upper unitriangular left masks.
The directions on the right may have any horizontal Pascal block.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Fil
namespace Core
open OAI.LinearAlgebra NormalForm MvPolynomial OAI.NumberTheory.ABC.Witt

variable {s : ℕ} (p : ℕ) [Fact p.Prime] [NeZero s] [Fact (2 ≤ s)]

/-- Translate the projected cell by a known integral matrix. -/
private def translate (g : G s ℤ) : G s (W p s (MvPolynomial (Slot s) (ZMod p))) :=
  N (liftZ p g * sectionPt p X)

private def point (g : G s ℤ) : Slot s → MvPolynomial (Slot s) (ZMod p) :=
  read (translate p g)

private theorem hasDegree_translate (g : G s ℤ) :
    HasDegree (carnot p) (translate p g) :=
  ((hasDegree_liftZ p g).mul (degree_section p (fun _ => Deg.X le_rfl))).normal

private theorem aeval_translate {R : Type} [CommRing R] [Algebra (ZMod p) R]
    (g : G s ℤ) (x : Slot s → R) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate p g) =
      N (liftZ p g * sectionPt p x) := by
  simp only [translate, map_N, map_mul, map_liftZ, map_section, aeval_X]

private theorem center (g : G s ℤ) :
    ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
      WDeg (carnot p) s θ ∧ ∀ y : ℤ,
        W.map (aeval (point p (g * central s y))) θ = y + centerVar p s := by
  let d : G s (W p s (MvPolynomial (Slot s) (ZMod p))) :=
    liftZ p g⁻¹ * complete p g X
  refine ⟨entry (N d) (Root.top s), ?_, ?_⟩
  · have hd : HasDegree (carnot p) d :=
      (hasDegree_liftZ p _).mul (degree_complete p _ (fun _ => Deg.X le_rfl))
    simpa only [Root.step_top] using hd.normal (Root.top s)
  intro y
  unfold d
  rw [← entry_map, map_N, map_mul, map_liftZ, map_complete]
  simp only [aeval_X, point, translate, map_inv, map_mul, liftZ_central]
  rw [← N_mul_N, recover_mask, N_mul_N, mul_assoc, inv_mul_cancel_left, ← N_mul_N,
    ((isL_N _).central_mul _).N_eq_self, entry_central_mul, ite_eq_left rfl]
  congr 1
  apply W.ext
  intro j
  exact congrFun (read_section (p := p) (X (R := ZMod p) (σ := Slot s))) (Slot.central j)

/-- Deform the translating element by dilation from zero to one. -/
private theorem tri (g : G s ℤ) (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point p g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (read (N (Unitriangular.scale (W.teich (X none)) (liftZ p g) *
    sectionPt p (fun v => X (some v)))))
  · intro v
    apply HasDegree.onSlot (v := v.old)
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled p g (WDeg.teich (Deg.X le_rfl))
    · exact degree_section p fun _ => Deg.X le_rfl
  · intro v
    simp only [map_read, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_section, Option.elim_some, read_section]
  · intro v
    simp only [map_read, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, map_liftZ,
      map_section, Option.elim_some, point, translate]

variable (r : G s ℤ) (hr : Allowed r)
include hr
private theorem axis_change (g : G s ℤ) (x : ℤ)
    {σ : Type} {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {Δ : G s (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ) (hP : Pascal Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))}
    (hu : WLow w 1 u) (hz : W.base z = x + W.base u) :
    ∃ change : Slot s → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, read (N (liftZ p g * axis r z * Δ)) v =
        aeval change (point p (g * axis r x) v) := by
  let h := axis r (z - (x + u))
  have hh : IsH h := isH_axis p r (by rw [map_sub, map_add, map_intCast, hz, sub_self])
  have hz' : axis r z = axis r (x : W p s _) * axis r u * h := by
    unfold h
    rw [← hr.1, ← hr.1, add_sub_cancel]
  let δ := axis r u * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (isSmall_axis p r hw hu).mul (hΔ.conj hw h)
  have he : liftZ p g * axis r z * Δ = liftZ p (g * axis r x) * δ * h := by
    rw [hz', map_mul, liftZ_axis]
    simp only [δ, ← mul_assoc, inv_mul_cancel_right]
  have hp : Pascal δ := (hr.2 _).mul (((hr.2 _).mul hP).mul (hr.inv _))
  refine ⟨read (N δ), fun v => hδ.normal.onSlot v.old, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, point, map_read, aeval_translate, ← N_mul_N _ (sectionPt p _), N_section hp, N_mul_N]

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
  refine ⟨read (N (liftZ p g * axis r z *
    sectionPt p (fun v => X (some v)))), ?_, ?_, ?_⟩
  · intro v
    apply HasDegree.onSlot (v := v.old)
    apply HasDegree.normal
    apply HasDegree.mul
    · refine (hasDegree_liftZ p g).mul (hasDegree_scaled p r ?_)
      exact ((degree_int p t).mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact degree_section p fun _ => Deg.X le_rfl
  · intro v
    simp only [z, map_read, map_N, map_mul, map_liftZ, map_axis, map_add, map_intCast,
      W.map_teich, map_sub, map_section, aeval_X, Option.elim_none, Option.elim_some,
      sub_self, map_zero, add_zero, point, translate, liftZ_axis]
  · intro x
    simp only [z, map_read, map_N, map_mul, map_liftZ, map_axis, map_add, map_intCast,
      W.map_teich, map_sub, map_section, aeval_X, Option.elim_none, Option.elim_some]
    refine axis_change p r hr g x (u := W.teich (X none)) ?_ ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact pow_nonneg (Nat.cast_nonneg p) _
    · refine low_section p ?_ (fun _ => Low.X le_rfl)
      rintro (_ | j)
      · exact zero_le_one
      · exact pow_nonneg (Nat.cast_nonneg p) _
    · exact pascal_section _
    · exact WLow.teich (Low.X le_rfl)
    · rw [map_add, map_intCast, W.base_teich, add_sub_cancel, W.base_teich]


omit hr in
public theorem exists_orbit : Nonempty (Orbit p s) := by
  exact ⟨⟨point p, fun g v => (hasDegree_translate p g).onSlot v.old,
    tri p, center p, fun g r hr => axis_line p r hr g⟩⟩

end Core
end OAI.NumberTheory.ABC.Decoder.Fil
