import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
Selected algebraic steps of the proof of the uniform sparse power bound.
The height inequalities, zero estimate and asymptotic arguments are in the note.
-/

namespace UniformDigits
open Finset Matrix

section Determinant

variable {ι J R : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    [CommRing R]

/-- A common set of r rows modulo s forces a precise block determinant
identity, without division or an assumption on the rank of the rows. -/
theorem scale_identity (A : Matrix ι J R) (B : Matrix J ι R)
    (E : Matrix ι ι R) (s : R) :
    s ^ Fintype.card J * (A * B + s • E).det =
      s ^ Fintype.card ι * (fromBlocks (s • (1 : Matrix J J R)) B (-A) E).det := by
  let L : Matrix (J ⊕ ι) (J ⊕ ι) R :=
    fromBlocks (s • (1 : Matrix J J R)) 0 0 (1 : Matrix ι ι R)
  let M : Matrix (J ⊕ ι) (J ⊕ ι) R :=
    fromBlocks (1 : Matrix J J R) 0 0 (s • (1 : Matrix ι ι R))
  have h : L * fromBlocks 1 B (-A) (s • E) =
      fromBlocks (s • (1 : Matrix J J R)) B (-A) E * M := by
    unfold L M
    simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul]
  have hL : L.det = s ^ Fintype.card J := by
    unfold L
    rw [det_fromBlocks_zero₂₁, det_smul]
    simp
  have hM : M.det = s ^ Fintype.card ι := by
    unfold M
    rw [det_fromBlocks_zero₂₁, det_smul]
    simp
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, hL, hM, det_fromBlocks_one₁₁, Matrix.neg_mul, sub_neg_eq_add,
    add_comm, mul_comm _ (s ^ Fintype.card ι)] at hd
  exact hd

/-- In particular, if the errors are multiples of p^m, at least
m(N-r) powers of p divide the determinant. This applies over ℤ_[p]. -/
theorem determinant_dvd [IsDomain R] (A : Matrix ι J R) (B : Matrix J ι R)
    (E : Matrix ι ι R) {p : R} (hp : p ≠ 0) (m : ℕ) :
    p ^ (m * (Fintype.card ι - Fintype.card J)) ∣ (A * B + p^m • E).det := by
  by_cases h : Fintype.card J ≤ Fintype.card ι
  · rw [pow_mul]
    refine ⟨(fromBlocks (p^m • (1 : Matrix J J R)) B (-A) E).det, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card J) (pow_ne_zero m hp))
    rw [scale_identity, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), mul_zero, pow_zero]
  exact one_dvd _

end Determinant

section Projections

/-- A triangular system of additive tests separates a sum of choices.
Only the values at the given indices need to be recoverable. -/
theorem triangular {ι E A : Type*} [LinearOrder ι] [AddCommGroup E]
    [AddCommGroup A] (S : Finset ι) (d : ι → E →+ A)
    (X Y : ι → E)
    (ht : ∀ i ∈ S, ∀ j ∈ S, i < j → d i (X j) = d i (Y j))
    (hi : ∀ i ∈ S, d i (X i) = d i (Y i) → X i = Y i)
    (he : ∑ i ∈ S, X i = ∑ i ∈ S, Y i) :
    ∀ i ∈ S, X i = Y i := by
  classical
  by_contra! h
  let D := S.filter fun i => X i ≠ Y i
  have hn : D.Nonempty := by
    obtain ⟨i,hiS,hne⟩ := h
    exact ⟨i,mem_filter.mpr ⟨hiS,hne⟩⟩
  let i := D.min' hn
  obtain ⟨hiS,hne⟩ := mem_filter.mp (show i ∈ D from min'_mem D hn)
  have he' := congrArg (d i) he
  rw [map_sum,map_sum, ← add_sum_erase S _ hiS, ← add_sum_erase S
    (fun j => d i (Y j)) hiS] at he'
  have hr : ∑ j ∈ S.erase i, d i (X j) = ∑ j ∈ S.erase i, d i (Y j) := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hji, hjS⟩ := mem_erase.mp hj
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hxy : X j = Y j := by
        by_contra hne'
        exact (not_le_of_gt hlt) (min'_le D j (mem_filter.mpr ⟨hjS,hne'⟩))
      rw [hxy]
    exact ht i hiS j hjS hgt
  rw [hr] at he'
  exact hne (hi i hiS (add_right_cancel he'))

/-- The extra parameter in the pivot direction can be recovered
together with the common shift, even when f is zero. -/
theorem pivot_unique {a b k c e : ℤ} (hab : |a-b| < k)
    (he : a+k*c = b+k*e) : a = b ∧ c = e := by
  have hk : 0 < k := lt_of_le_of_lt (abs_nonneg _) hab
  have h : a-b = k*(e-c) := by linarith
  rw [h, abs_mul, abs_of_pos hk] at hab
  have hce : c = e := by
    by_contra hn
    have := mul_le_mul_of_nonneg_left (show 1 ≤ |e-c| by
      exact Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))) hk.le
    linarith
  subst e
  exact ⟨add_right_cancel he,rfl⟩

/-- Summing the consecutive differences is the common-shift step
in the projected argument. -/
theorem common_shift {E : Type*} [AddCommGroup E] (w : ℕ → E)
    (f k : ℕ) :
    (k • w 0 - w 1) + ∑ i ∈ range f, (w (i+1) - w (i+1+1)) =
      k • w 0 - w (f+1) := by
  rw [sum_range_sub' (fun i => w (i+1))]
  abel

/-- Each cumulative unit in the telescoping product occurs with
the correct net exponent. -/
theorem cumulative (l : ℕ → ℤ) (r : ℕ) :
    (∑ i ∈ range r, (l (i+1)-l i)) + l 0 = l r := by
  rw [sum_range_sub l, sub_add_cancel]

end Projections

/-- The extra indices after multiplication of binomial polynomials
lie in a simplex enlarged by the cost of the new Mahler indices.
This uses only the positive increases at the separate coordinates. -/
theorem shifted_simplex {ι : Type*} (S : Finset ι) (s v r : ι → ℕ)
    {V b u t J R : ℕ} (hR : b ≤ J*R) (hV : ∑ i ∈ S, s i * v i < V)
    (hc : J * (t - u) + ∑ i ∈ S, s i * (r i - v i) < b) :
    t < u + R ∧ (∑ i ∈ S, s i * r i) < V + b := by
  have ha : ∑ i ∈ S, s i * r i ≤
      (∑ i ∈ S, s i * v i) + ∑ i ∈ S, s i * (r i - v i) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hj : t - u < R := by
    by_contra! h
    have := Nat.mul_le_mul_left J h
    omega
  omega

/-- Relative cost when the enlarged family occupies less than half
of the rows. -/
theorem forced_cost {U b V W T m : ℕ}
    (h : 2*((U+b)*W) ≤ U*T*V) :
    m*(U*T*V) ≤ 2*(m*(U*T*V-(U+b)*W)) := by
  rw [← Nat.mul_left_comm m 2]
  exact Nat.mul_le_mul_left m (by omega)

section Incidence

/-- The gap from the harmonic and linear penalties in the random
hyperplane argument. The step penalty has already been paid. -/
theorem incidence_gap (u d : ℕ) {f : ℕ → ℝ} {a L C Y : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : ∀ i < d, f (i+1) = f i + 1/(8*a) + 1/(((i:ℝ)+1)*L))
    (hu : u < d) (hc : f d - f u - 1/(16*a) ≤ C - Y) :
    ((d:ℝ)-u)/(d*L) ≤ C - Y := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hu
  have lb : ∀ i ∈ Ico u d, 1/(8*a)+1/((d:ℝ)*L) ≤ f (i+1) - f i := by
    intro i hi
    have hi' := (mem_Ico.mp hi).2
    rw [h i hi', add_sub_right_comm, add_sub_cancel_left]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hL.le)) _
  have gap := sum_le_sum lb
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hu.le,
    sum_Ico_eq_sub _ hu.le, sum_range_sub f, sum_range_sub f] at gap
  have hdu : (u:ℝ) + 1 ≤ d := by exact_mod_cast hu
  have hcost : 1/(16*a) ≤ ((d:ℝ)-u) * (1/(8*a)) := by
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ d - (u:ℝ) by linarith)
      (show 0 ≤ 1/(8*a) by positivity)
    have h₀ : (1:ℝ)/(16*a) ≤ 1/(8*a) := by
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  rw [mul_add, ← mul_div_assoc _ _ ((d:ℝ)*L), mul_one] at gap
  linarith

end Incidence

end UniformDigits
