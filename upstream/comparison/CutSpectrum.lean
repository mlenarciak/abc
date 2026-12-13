module

/- A compact spectral test for regularized decomposition costs.
The real-valued functions in this module are logarithms. The analytic
input is continuity and compactness. The algebraic input is the
finite-family comparison inequality explicitly named below. -/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace ABCHeight.CutDual

@[expose] public section

variable {S Ω : Type} [TopologicalSpace Ω]

/-- Abstract log prices, including one common unit of cost and value.
One binary full diagonal supplies this unit in the tensor application. -/
structure Family (S Ω : Type) [TopologicalSpace Ω] where
  w : S → ℝ
  f : S → Ω → ℝ
  hw : ∀ y, 0 ≤ w y
  hf : ∀ y i, 0 ≤ f y i
  cont : ∀ y, Continuous (f y)
  unit : ∃ y, w y = 1 ∧ ∀ i, f y i = 1

namespace Family
variable (A : Family S Ω)

/-- A scaled point of the spectrum is allowed if it pays at most
the specified cost on every tensor. -/
def Allowed (i : Ω) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ ∀ y, t*A.f y i ≤ A.w y

/-- A finite family of competing powers covers the whole spectrum.
The additive charge by its cardinality is a weak version of log cardinality.
The application proves this inequality by strict spectral comparison. -/
def Comparison (x : S) (k : ℝ) : Prop :=
  ∀ (n : ℕ) (I : Finset (S × ℕ)) (b : ℝ), 0 < n →
    (∀ p ∈ I, 0 < p.2 ∧ (p.2:ℝ)*A.w p.1 ≤ b) →
    (∀ i, ∃ p ∈ I, (n:ℝ)*A.f x i < (p.2:ℝ)*A.f p.1 i) →
    (n:ℝ)*k ≤ b+I.card

private theorem powers {x f w r : ℝ} (hx : 0 ≤ x) (hf : 0 < f)
    (hw : 0 ≤ w) (h : x*w < r*f) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ (n:ℝ)*x < (k:ℝ)*f ∧ (k:ℝ)*w < (n:ℝ)*r := by
  have hd : 0 < r*f-x*w := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (f*w/(r*f-x*w))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let k := ⌊(n:ℝ)*x/f⌋₊+1
  have hk : (k:ℝ) = (⌊(n:ℝ)*x/f⌋₊:ℝ)+1 := by simp [k]
  refine ⟨n,k,by exact_mod_cast hn',Nat.succ_pos _,?_,?_⟩
  · rw [← div_lt_iff₀ hf,hk]
    exact Nat.lt_floor_add_one _
  have hb : (k:ℝ)*f ≤ (n:ℝ)*x+f := by
    rw [hk,add_mul,one_mul]
    exact add_le_add_left ((le_div_iff₀ hf).mp (Nat.floor_le (by positivity))) _
  apply lt_of_mul_lt_mul_right _ hf.le
  have h₁ := mul_le_mul_of_nonneg_right hb hw
  have h₂ := (div_lt_iff₀ hd).mp hn
  linarith

private theorem local_witness (x : S) {r : ℝ} (hr : 0 < r)
    (hd : ∀ i t, A.Allowed i t → t*A.f x i < r) (i : Ω) :
    ∃ y : S, ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
      (n:ℝ)*A.f x i < (k:ℝ)*A.f y i ∧ (k:ℝ)*A.w y < (n:ℝ)*r := by
  by_cases hx : A.f x i < r
  · obtain ⟨y,hw,hf⟩ := A.unit
    refine ⟨y,powers (A.hf x i) (by rw [hf];norm_num) (A.hw y) ?_⟩
    rwa [hw,hf,mul_one,mul_one]
  have hi := le_of_not_gt hx
  have hp := hr.trans_le hi
  have ht : 0 ≤ r/A.f x i := div_nonneg hr.le hp.le
  have hu : r/A.f x i ≤ 1 := (div_le_one hp).mpr hi
  have fail : ¬ ∀ y, r/A.f x i*A.f y i ≤ A.w y := by
    intro hy
    have hh := hd i _ ⟨ht,hu,hy⟩
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    exact (lt_irrefl _ hh)
  push Not at fail
  obtain ⟨y,hy⟩ := fail
  have hf : 0 < A.f y i := by
    by_contra! h
    exact (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos ht h).trans (A.hw y))) hy
  rw [div_mul_eq_mul_div,lt_div_iff₀ hp] at hy
  exact ⟨y,powers (A.hf x i) hf (A.hw y) (by simpa only [mul_comm (A.f x i)] using hy)⟩

variable [CompactSpace Ω]

/-- A common power of x works for all points of the spectrum. -/
theorem finite_cover (x : S) {r : ℝ} (hr : 0 < r)
    (hd : ∀ i t, A.Allowed i t → t*A.f x i < r) :
    ∃ n : ℕ, ∃ I : Finset (S × ℕ), 0 < n ∧
      (∀ p ∈ I, 0 < p.2 ∧ (p.2:ℝ)*A.w p.1 < (n:ℝ)*r) ∧
      ∀ i, ∃ p ∈ I, (n:ℝ)*A.f x i < (p.2:ℝ)*A.f p.1 i := by
  classical
  choose y n k hn hk hf hw using A.local_witness x hr hd
  let U := fun i : Ω ↦ {j | (n i:ℝ)*A.f x j < (k i:ℝ)*A.f (y i) j}
  have ho : ∀ i, IsOpen (U i) := fun i ↦
    isOpen_lt (continuous_const.mul (A.cont _)) (continuous_const.mul (A.cont _))
  have hs : (Set.univ : Set Ω) ⊆ ⋃ i, U i :=
    fun i _ ↦ Set.mem_iUnion.mpr ⟨i,hf i⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover U ho hs
  let N := ∏ i ∈ D, n i
  have hN : 0 < N := Finset.prod_pos fun i _ ↦ hn i
  let q := fun i ↦ N / n i
  have he : ∀ i ∈ D, q i * n i = N :=
    fun i hi ↦ Nat.div_mul_cancel (Finset.dvd_prod_of_mem n hi)
  have he' : ∀ i ∈ D, (q i:ℝ) * (n i:ℝ) = N :=
    fun i hi ↦ by exact_mod_cast he i hi
  have hq : ∀ i ∈ D, 0 < q i := by
    intro i hi
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    have hh := he i hi
    rw [hz,zero_mul] at hh
    exact hN.ne hh
  let Z := fun i ↦ (y i,q i * k i)
  refine ⟨N,D.image Z,hN,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    refine ⟨Nat.mul_pos (hq i hi) (hk i),?_⟩
    change ((q i*k i:ℕ):ℝ)*A.w (y i) < _
    rw [Nat.cast_mul,← he' i hi,mul_assoc,mul_assoc]
    exact mul_lt_mul_of_pos_left (hw i) (by exact_mod_cast hq i hi)
  · intro j
    obtain ⟨i,hi,hij⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ j))
    refine ⟨Z i,Finset.mem_image_of_mem Z hi,?_⟩
    change _ < ((q i*k i:ℕ):ℝ)*A.f (y i) j
    rw [Nat.cast_mul,← he' i hi,mul_assoc,mul_assoc]
    exact mul_lt_mul_of_pos_left hij (by exact_mod_cast hq i hi)

omit [CompactSpace Ω] in
private theorem discard_overhead (x : S) {k : ℝ} (hc : A.Comparison x k)
    {r : ℝ} {n : ℕ} {I : Finset (S × ℕ)} (hn : 0 < n)
    (hw : ∀ p ∈ I, 0 < p.2 ∧ (p.2:ℝ)*A.w p.1 < (n:ℝ)*r)
    (hf : ∀ i, ∃ p ∈ I, (n:ℝ)*A.f x i < (p.2:ℝ)*A.f p.1 i) : k ≤ r := by
  classical
  by_contra! h
  have hd : 0 < (n:ℝ)*(k-r) := mul_pos (by exact_mod_cast hn) (sub_pos.mpr h)
  obtain ⟨j,hj⟩ := exists_nat_gt ((I.card:ℝ) / ((n:ℝ)*(k-r)))
  have hj' : 0 < (j:ℝ) := lt_of_le_of_lt (by positivity) hj
  have hj'' : 0 < j := by exact_mod_cast hj'
  let Z := fun p : S × ℕ ↦ (p.1,j*p.2)
  have hw' : ∀ p ∈ I.image Z, 0 < p.2 ∧ (p.2:ℝ)*A.w p.1 ≤ (j:ℝ)*n*r := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    refine ⟨Nat.mul_pos hj'' (hw q hq).1,?_⟩
    change ((j*q.2:ℕ):ℝ)*A.w q.1 ≤ _
    rw [Nat.cast_mul,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw q hq).2.le hj'.le
  have hf' : ∀ i, ∃ p ∈ I.image Z, ((j*n:ℕ):ℝ)*A.f x i < (p.2:ℝ)*A.f p.1 i := by
    intro i
    obtain ⟨q,hq,hl⟩ := hf i
    refine ⟨Z q,Finset.mem_image_of_mem Z hq,?_⟩
    change _ < ((j*q.2:ℕ):ℝ)*A.f q.1 i
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc]
    exact mul_lt_mul_of_pos_left hl hj'
  have hb := hc _ _ _ (Nat.mul_pos hj'' hn) hw' hf'
  rw [Nat.cast_mul] at hb
  have hcard : ((I.image Z).card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_image_le
  have h₁ := (div_lt_iff₀ hd).mp hj
  linarith

/-- Duality for any regularized log cost satisfying the elementary
lower tests and strict finite comparison. -/
theorem dual_iff (x : S) {k r : ℝ} (hc : A.Comparison x k)
    (hl : ∀ i t, A.Allowed i t → t*A.f x i ≤ k) (hr : 0 ≤ r) :
    k ≤ r ↔ ∀ i t, A.Allowed i t → t*A.f x i ≤ r := by
  refine ⟨fun h i t hi ↦ (hl i t hi).trans h,?_⟩
  intro h
  by_contra! hk
  let s := (k+r)/2
  have hs : 0 < s := by dsimp [s];linarith
  have hds : ∀ i t, A.Allowed i t → t*A.f x i < s := by
    intro i t hi
    dsimp [s]
    linarith [h i t hi]
  obtain ⟨n,I,hn,hw,hf⟩ := A.finite_cover x hs hds
  have hle : k ≤ s := A.discard_overhead x hc hn hw hf
  dsimp [s] at hle
  linarith

end Family
end
end ABCHeight.CutDual

#print axioms ABCHeight.CutDual.Family.finite_cover
#print axioms ABCHeight.CutDual.Family.dual_iff
