import BrightKernel
import BrightTransfer

/-!
# A single geometric input

The short-vector assumption quantifies over arbitrary real invertible
square matrices and uses no arithmetic data. We apply it to a finite
index subgroup by choosing an integral basis whose determinant equals
the subgroup index, then apply the result to the congruence kernel.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma subgroup_matrix (N : AddSubgroup (ι → ℤ)) [N.FiniteIndex] :
    ∃ B : Matrix ι ι ℝ, |B.det| = (N.index : ℝ) ∧
      ∀ z : ι → ℤ, z ≠ 0 → ∃ y : ι → ℤ, y ∈ N ∧ y ≠ 0 ∧
        B.mulVec (fun i => (z i : ℝ)) = fun i => (y i : ℝ) := by
  have hd : Module.finrank ℤ N = Fintype.card ι :=
    (AddSubgroup.finrank_eq_of_finiteIndex N).trans (Module.finrank_pi ℤ)
  let b : Module.Basis ι ℤ N :=
    (Module.finBasisOfFinrankEq ℤ N hd).reindex (Fintype.equivFin ι).symm
  let C : Matrix ι ι ℤ := (Matrix.of fun i => (b i : ι → ℤ)).transpose
  have hdet : N.index = C.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) N b,
      Pi.basisFun_det_apply, show C = _ from rfl, Matrix.det_transpose]
  let B := (Int.castRingHom ℝ).mapMatrix C
  have hm : |B.det| = (N.index : ℝ) := by
    rw [hdet]
    unfold B
    rw [← RingHom.map_det]
    change |(C.det : ℝ)| = _
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hi : B.det ≠ 0 := by
    have hp : (0 : ℝ) < N.index := by
      exact_mod_cast Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := N))
    exact abs_pos.mp (by rwa [hm])
  refine ⟨B, hm, fun z hz => ?_⟩
  let y := C.mulVec z
  have he : B.mulVec (fun i => (z i : ℝ)) = fun i => (y i : ℝ) := by
    funext i
    exact ((Int.castRingHom ℝ).map_mulVec C z i).symm
  refine ⟨y, ?_, ?_, he⟩
  · have hf : y = ∑ i, z i • (b i : ι → ℤ) := by
      funext j
      simp [y, C, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hf]
    exact N.sum_mem fun i _ => N.zsmul_mem (b i).property _
  · intro hy
    have hinj := Matrix.mulVec_injective_of_isUnit
      ((B.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hi))
    have hg : (fun i => (z i : ℝ)) = 0 := by
      apply hinj
      rw [he, hy]
      simp
      rfl
    apply hz
    funext i
    have hv := congrFun hg i
    simpa using hv

/-- A homogeneous bound for the shortest vector of an arbitrary
invertible real matrix in dimension n+1. -/
def MatrixBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n + 1 →
    ∀ A : Matrix I I ℝ, A.det ≠ 0 →
      ∃ z : I → ℤ, z ≠ 0 ∧ l1 A z ≤ C * |A.det| ^ (1 / ((n : ℝ) + 1))

lemma MatrixBound.subgroup {n : ℕ} {C : ℝ} (h : MatrixBound n C)
    (hc : Fintype.card ι = n + 1) (A : Matrix ι ι ℝ) (ha : A.det ≠ 0)
    (N : AddSubgroup (ι → ℤ)) [N.FiniteIndex] :
    ∃ y : ι → ℤ, y ∈ N ∧ y ≠ 0 ∧
      l1 A y ≤ C * (|A.det| * (N.index : ℝ)) ^ (1 / ((n : ℝ) + 1)) := by
  obtain ⟨B, hb, hB⟩ := subgroup_matrix N
  have hi : B.det ≠ 0 := by
    have hp : (0 : ℝ) < N.index := by
      exact_mod_cast Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := N))
    exact abs_pos.mp (by rwa [hb])
  obtain ⟨z, hz, he⟩ := h ι hc (A * B) (by rw [Matrix.det_mul]; exact mul_ne_zero ha hi)
  obtain ⟨y, hy, hny, hyz⟩ := hB z hz
  refine ⟨y, hy, hny, ?_⟩
  unfold l1 at he ⊢
  simp only [← Matrix.mulVec_mulVec, hyz, Matrix.det_mul, abs_mul, hb] at he
  exact he

theorem MatrixBound.short {s : Finset ℕ} {C : ℝ} (h : MatrixBound s.card C)
    (hC : 0 ≤ C) (hs : PrimeSet s) (ho : OddSet s) (hne : s.Nonempty) :
    Short s (C * (volume s) ^ (1 / ((s.card : ℝ) + 1))) := by
  let N := (congruence ho).ker
  have : N.FiniteIndex := AddSubgroup.finiteIndex_ker (congruence ho)
  obtain ⟨x, hx, hn, hl⟩ :=
    h.subgroup (coord_card s) (frame s) (frame_det_pos hs hne).ne' N
  refine ⟨unpack x, x (.inr ()), unpack_ne hn, kernel_mod ho hx, ?_⟩
  rw [← frame_length]
  exact hl.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (frame_volume hs ho hne) (by positivity)) hC)

/-- Only a uniform asymptotic lattice estimate and the PNT are needed. -/
def LatticeInput (D : ℝ) : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ n : ℕ in atTop,
    MatrixBound n (D / exp 1 * a * ((n : ℝ) + 1))

theorem LatticeInput.short {D : ℝ} (h : LatticeInput D) (hD : 0 < D) :
    ShortVectorInput D := by
  intro a ha
  have ha' : 0 < a := by linarith
  filter_upwards [h a ha, eventually_gt_atTop 0] with n he hn
  have hne : (primes n).Nonempty := Finset.card_pos.mp (by simpa only [primes_card] using hn)
  have he' : MatrixBound (primes n).card (D / exp 1 * a * ((n : ℝ) + 1)) := by
    simpa only [primes_card] using he
  simpa only [primes_card] using he'.short (by positivity)
    (primes_prime n) (primes_odd n) hne

theorem LatticeInput.family {D : ℝ} (h : LatticeInput D) (hD : 0 < D)
    (hp : PrimeCountInput) : Family (2 / D) :=
  (h.short hD).family hD hp.slope

end BrightABC
