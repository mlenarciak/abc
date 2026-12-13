module

public import PriceMinors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-!
A three-axis family of tensors with two complementary defects.
Each summand lacks precisely one independent row family. The sum
has all three, even when the coefficients are chosen in advance.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Cuts

open Matrix Finset Real

abbrev Cube (n : ℕ) := Fin n × Fin n × Fin n

variable {K : Type} [Field K] {n : ℕ}

/-- The three one-versus-two matrix views. -/
def view₁ (T : Cube n → K) : Matrix (Fin n) (Fin n × Fin n) K :=
  Matrix.of fun i jk => T (i,jk)

def view₂ (T : Cube n → K) : Matrix (Fin n) (Fin n × Fin n) K :=
  Matrix.of fun j ik => T (ik.1,j,ik.2)

def view₃ (T : Cube n → K) : Matrix (Fin n) (Fin n × Fin n) K :=
  Matrix.of fun k ij => T (ij.1,ij.2,k)

def cost (a b c : ℝ) (T : Cube n → K) :=
  a*log (view₁ T).rank + b*log (view₂ T).rank + c*log (view₃ T).rank

variable [NeZero n]

def fork (x y : K) (z : Cube n) : K :=
  (if z.1=0 ∧ z.2.1=z.2.2 then x else 0) +
  (if z.2.1=0 ∧ z.1=z.2.2 then y else 0)

lemma split (x y : K) : (fork x y : Cube n → K) = fork x 0 + fork 0 y := by
  ext z
  simp [fork]

omit [NeZero n] in
private lemma upper (A : Matrix (Fin n) (Fin n × Fin n) K) : A.rank ≤ n :=
  A.rank_le_card_height.trans (Fintype.card_fin n).le

omit [NeZero n] in
lemma full {A : Matrix (Fin n) (Fin n × Fin n) K} (f : Fin n → Fin n × Fin n)
    (diag : ∀ i, A i (f i) ≠ 0) (off : ∀ i j, i ≠ j → A i (f j) = 0) :
    A.rank = n := by
  have he : A.submatrix id f = Matrix.diagonal (fun i => A i (f i)) := by
    ext i j
    by_cases h : i=j
    · simp [h]
    · simp [h,off i j h]
  refine le_antisymm (upper A) ((A.le_rank_iff_minor n).mpr ⟨id,f,?_⟩)
  rw [he,det_diagonal]
  exact prod_ne_zero_iff.mpr (fun i _ => diag i)

lemma cost_fork (a b c : ℝ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0) :
    cost a b c (fork x y : Cube n → K) = (a+b+c)*log n := by
  have h₁ : (view₁ (fork x y : Cube n → K)).rank = n := by
    apply full (fun j => (0,j))
    · intro i
      by_cases h : i=0 <;> simp [view₁,fork,h,hz,hy]
    · intro i j h
      by_cases h' : i=0
      · subst i
        simp [view₁,fork,h]
      · simp [view₁,fork,h,h']
  have h₂ : (view₂ (fork x y : Cube n → K)).rank = n := by
    apply full (fun i => (0,i))
    · intro i
      by_cases h : i=0 <;> simp [view₂,fork,h,hz,hx]
    · intro i j h
      by_cases h' : i=0
      · subst i
        simp [view₂,fork,h]
      · simp [view₂,fork,h,h']
  have h₃ : (view₃ (fork x y : Cube n → K)).rank = n := by
    apply full (fun j => (0,j))
    · intro i
      by_cases h : i=0 <;> simp [view₃,fork,h,hz,hx]
    · intro i j h
      by_cases h' : j=0
      · subst j
        simp [view₃,fork,Ne.symm h]
      · simp [view₃,fork,Ne.symm h,h']
  rw [cost,h₁,h₂,h₃]
  ring

private lemma log_small {x y : ℕ} (h : x ≤ y) : log x ≤ log y := by
  by_cases hx : x=0
  · simpa [hx] using log_natCast_nonneg y
  exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)) (Nat.cast_le.mpr h)

lemma cost_left {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x : K) :
    cost a b c (fork x 0 : Cube n → K) ≤ (b+c)*log n := by
  have h₁ : (view₁ (fork x 0 : Cube n → K)).rank ≤ 1 := by
    rw [← card_singleton (0:Fin n)]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have hh : i ≠ 0 := by simpa using hi
    ext j
    simp [view₁,Matrix.row,fork,hh]
  have h : log (view₁ (fork x 0 : Cube n → K)).rank ≤ 0 := by simpa using log_small h₁
  rw [cost,add_mul]
  exact add_le_add (le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos ha h))
    (mul_le_mul_of_nonneg_left (log_small (upper _)) hb))
    (mul_le_mul_of_nonneg_left (log_small (upper _)) hc)

lemma cost_right {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (y : K) :
    cost a b c (fork 0 y : Cube n → K) ≤ (a+c)*log n := by
  have h₂ : (view₂ (fork 0 y : Cube n → K)).rank ≤ 1 := by
    rw [← card_singleton (0:Fin n)]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have hh : i ≠ 0 := by simpa using hi
    ext j
    simp [view₂,Matrix.row,fork,hh]
  have h : log (view₂ (fork 0 y : Cube n → K)).rank ≤ 0 := by simpa using log_small h₂
  rw [cost,add_mul]
  exact add_le_add (le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb h))
    (mul_le_mul_of_nonneg_left (log_small (upper _)) ha))
    (mul_le_mul_of_nonneg_left (log_small (upper _)) hc)

omit [NeZero n] in
lemma cost_zero (a b c : ℝ) : cost a b c (0 : Cube n → K) = 0 := by
  have h₁ : view₁ (0 : Cube n → K) = 0 := rfl
  have h₂ : view₂ (0 : Cube n → K) = 0 := rfl
  have h₃ : view₃ (0 : Cube n → K) = 0 := rfl
  simp [cost,h₁,h₂,h₃]

end ABCHeight.Cuts
