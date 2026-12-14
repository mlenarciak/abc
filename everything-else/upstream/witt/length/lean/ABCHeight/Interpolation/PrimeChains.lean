import ABCHeight.Interpolation.Moore
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Short chains in the high positions

Index i is the slot of weight i+1. Write i+1 as u p^b with p∤u.
For i+1 exceeding floor(r/p^d), each fixed u occurs with exponents b
in a window of length d.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset
open scoped Classical

def height (p i : ℕ) := (i+1).factorization p
def core (p i : ℕ) := (i+1) / p^(height p i)

lemma core_height (p i : ℕ) : p^(height p i) * core p i = i+1 :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

lemma core_pos (p i : ℕ) : 0 < core p i := by
  by_contra! h
  have he := core_height p i
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
  omega

lemma height_le (p i : ℕ) : height p i ≤ i :=
  Nat.le_of_lt_succ (Nat.factorization_lt _ (Nat.succ_ne_zero _))

lemma high_chain {p i j r d : ℕ} (hp : p.Prime)
    (hi : r / p^d ≤ i) (hj : j < r) (he : core p i = core p j) :
    height p j < height p i + d := by
  by_contra! h
  have hle := Nat.mul_le_mul_right (core p i) (Nat.pow_le_pow_right hp.pos h)
  have heq : p^(height p i + d) * core p i = (i+1)*p^d := by
    rw [pow_add, mul_right_comm, core_height]
  rw [heq, he, core_height] at hle
  have hut := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos d)).mp (Nat.lt_succ_of_le hi)
  exact hut.not_ge (hle.trans hj)

lemma high_chain_window {p r d : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hne : s.Nonempty) (hs : s ⊆ Ico (r / p^d) r)
    (he : ∀ i ∈ s, ∀ j ∈ s, core p i = core p j) :
    ∃ m, Set.InjOn (fun i => r-height p i) s ∧
      ∀ i ∈ s, m ≤ r-height p i ∧ r-height p i < m+d := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image s (height p) hne
  refine ⟨r-height p j,?_,?_⟩
  · intro a ha b hb hab
    have h₁ := (mem_Ico.mp (hs ha)).2
    have h₂ := (mem_Ico.mp (hs hb)).2
    have h₃ := height_le p a
    have h₄ := height_le p b
    change r - height p a = r - height p b at hab
    have heq : height p a = height p b := by omega
    have ht := core_height p a
    rw [heq, he _ ha _ hb, core_height] at ht
    omega
  · intro i hi
    have h₁ := mem_Ico.mp (hs hi)
    have h₂ := mem_Ico.mp (hs hj)
    have h₃ := hmax i hi
    have h₄ := high_chain hp h₁.1 h₂.2 (he _ hi _ hj)
    have h₅ := height_le p j
    omega

variable {K : Type*} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]

def tags (p r : ℕ) (v : Fin d → K) (i : ℕ) (l : Fin d) : K :=
  v l ^ p ^ (r - height p i)

private lemma power_groups [Infinite K] {s : Finset ℕ} {a : ℕ → K} {u : ℕ → ℕ}
    (h : ∀ z : K, ∑ i ∈ s, a i * z ^ u i = 0) (n : ℕ) :
    ∑ i ∈ s with u i = n, a i = 0 := by
  let Q : Polynomial K := ∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ u i
  have he : Q = 0 := by
    refine Polynomial.funext fun z => ?_
    simpa only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] using h z
  have hc : Q.coeff n = 0 := by rw [he, Polynomial.coeff_zero]
  unfold Q at hc
  rw [Polynomial.finsetSum_coeff] at hc
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hc
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hh : u i = n <;> simp [hh, Ne.symm]

/-- Joint evaluation functions on pairs (mark, sample) are independent. -/
theorem high_rows [Infinite K] {v : Fin d → K} (hv : IndependentMarks p v) (r : ℕ) :
    FreeRows (Ico (r/p^d) r) (rowSlope (core p) (tags p r v)) := by
  intro a ha i hi
  let s := (Ico (r/p^d) r).filter (fun j => core p j - 1 = core p i - 1)
  have hsi : i ∈ s := mem_filter.mpr ⟨hi,rfl⟩
  have hp := (Fact.out : p.Prime)
  obtain ⟨m,hinj,hw⟩ := high_chain_window hp ⟨i,hsi⟩ (filter_subset _ _) (by
    intro l hl j hj
    have h₁ := (mem_filter.mp hl).2
    have h₂ := (mem_filter.mp hj).2
    have h₃ := core_pos p l
    have h₄ := core_pos p j
    omega)
  have he (l : Fin d) :
      ∑ j ∈ s, (a j * (core p j : K)) * v l ^ p ^ (r-height p j) = 0 := by
    refine power_groups (s:=Ico (r/p^d) r)
      (a:=fun j => a j * (core p j : K) * v l ^ p ^ (r-height p j))
      (u:=fun j => core p j - 1) (fun z => ?_) _
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (ha (l,z))
    simp only [rowSlope, tags, slope]
    ring
  have hz := moore_window hv m hinj hw he i hsi
  have hc : (core p i : K) ≠ 0 := by
    exact fun h => Nat.not_dvd_ordCompl hp (Nat.succ_ne_zero i) ((CharP.cast_eq_zero_iff K p _).mp h)
  exact (mul_eq_zero.mp hz).resolve_right hc

end ABCHeight.Interpolation
