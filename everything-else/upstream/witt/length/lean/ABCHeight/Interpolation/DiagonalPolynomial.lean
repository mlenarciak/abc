import ABCHeight.Interpolation.AxisPolynomial

/-!
# The diagonal interpolation theorem for MvPolynomial

Set B to one in a homogeneous polynomial of degree a in B,z. If z_i
is replaced by B+t, then an output exponent d after this specialization
encodes a B exponent of a minus the sum of d, with t order d i. Thus
the cap D_i + (r-1)j on B-degree at order j is exactly the lower
weighted order condition for the weight that assigns r to t and 1
to the other variables.
-/

noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

def Uses (k : ℕ) (P : MP K) : Prop := ∀ d ∈ P.support, d.support ⊆ range k
def ordinary : Exp →+ ℕ := Finsupp.weight fun _ : ℕ => 1
def axisWeights (i r : ℕ) : ℕ → ℕ := fun a => if a = i then r else 1

lemma ordinary_size {k : ℕ} {d : Exp} (hd : d.support ⊆ range k) :
    ordinary d = size k (tailTuple d) := by
  rw [ordinary, Finsupp.weight_apply, Finsupp.sum_of_support_subset d hd]
  · simp [size, tailTuple]
  · intro j _
    exact zero_smul _ _

lemma axis_measure {k : ℕ} {d : Exp} (hd : d.support ⊆ range k) (i r j : ℕ) :
    Finsupp.weight (axisWeights i r) (d.erase i + Finsupp.single i j) =
      size k (put i (tailTuple d) 0) + r*j := by
  have he : (d.erase i).support ⊆ range k := by
    rw [Finsupp.support_erase]
    exact (erase_subset _ _).trans hd
  rw [map_add, Finsupp.weight_single, ← tail_erase, ← ordinary_size he]
  congr 1
  · rw [ordinary, Finsupp.weight_apply, Finsupp.weight_apply]
    refine sum_congr rfl fun x hx => ?_
    rw [Finsupp.support_erase] at hx
    simp [axisWeights, (mem_erase.mp hx).1]
  · simp [axisWeights, Nat.mul_comm]

theorem diagonal_polynomial (P : MP K) {k a r D₀ : ℕ} (D : ℕ → ℕ)
    (hr : 1 ≤ r) (hn : P ≠ 0) (hs : Uses k P)
    (hm : ∀ d ∈ P.support, ordinary d ≤ a)
    (hB : ∀ d ∈ P.support, a ≤ ordinary d + D₀)
    (had : ∀ i < k, ∀ d ∈ (aeval (shiftOne (K:=K) i) P).support,
      a ≤ Finsupp.weight (axisWeights i r) d + D i) :
    a ≤ r * D₀ + ∑ i ∈ range k, D i := by
  apply diagonal_interpolation D (P.support.image tailTuple) (tailCoeff P)
    hr (image_nonempty.mpr (support_nonempty.mpr hn))
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [tailCoeff_apply]
    exact mem_support_iff.mp hd
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [← ordinary_size (hs d hd)]
    exact hm d hd
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [← ordinary_size (hs d hd)]
    exact hB d hd
  · intro i hi x hx j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [← coeff_axis] at hj
    have ha := had i hi _ (mem_support_iff.mpr hj)
    rw [axis_measure (hs d hd)] at ha
    omega

end ABCHeight.Interpolation
