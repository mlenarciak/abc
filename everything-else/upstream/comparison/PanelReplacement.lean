import ProbeReplacement
import TwoSidedVolume

/-!
Two-sided budgets with congruent replacements. Neither collection of
contents needs to be pairwise coprime. A different matrix can witness
each pair of contents, provided it has the same determinant.
-/

namespace ProbeVolume

open Finset Matrix

variable {n : Type*} [DecidableEq n] [Fintype n]

lemma Weights.pair_dvd (g f : Weights n) {M : Matrix n n ℤ}
    (hg : g.valid M) (hf : f.valid M) (c p : ℕ)
    (div : ∀ i j, M i j ≠ 0 →
      (c:ℤ)^g.atCell i j * (p:ℤ)^f.atCell i j ∣ M i j) :
    c^g.value * p^f.value ∣ M.det.natAbs := by
  rw [← Int.ofNat_dvd_left, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  by_cases live : ∀ i, M (σ i) i ≠ 0
  · rw [← g.exact_value hg live, ← f.exact_value hf live,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => div _ _ (live i)
  push Not at live
  obtain ⟨i,hi⟩ := live
  rw [prod_eq_zero (f:=fun a => M (σ a) a) (mem_univ i) hi]
  exact dvd_zero _

theorem two_sided_replacement {ι κ : Type*} (s : Finset ι) (r : Finset κ)
    (d : ι → ℕ) (p : κ → ℕ) (ns : s.Nonempty) (nr : r.Nonempty)
    (g h f : Weights n) (M : Matrix n n ℤ) (nz : M.det ≠ 0)
    (hg : g.valid M) (hh : h.valid M) (a b m : ℕ)
    (budget : f.value = Fintype.card n - (g.value + h.value))
    (unique : ∀ i j, M i j ≠ 0 → g.atCell i j + h.atCell i j ≤ 1)
    (size : ∀ i j, M i j ≠ 0 → (M i j).natAbs ≤
      m^g.atCell i j * a^h.atCell i j * b^(1-(g.atCell i j + h.atCell i j)))
    (localData : ∀ t ∈ s, ∀ l ∈ r, ∃ N : Matrix n n ℤ,
        N.det = M.det ∧ g.valid N ∧ f.valid N ∧
        ∀ i j, N i j ≠ 0 →
          (d t:ℤ)^g.atCell i j * (p l:ℤ)^f.atCell i j ∣ N i j) :
    s.lcm d ^ g.value * r.lcm p ^ f.value ≤
      (Fintype.card n).factorial * (m^g.value * a^h.value * b^f.value) := by
  have est := g.estimate h M hg hh a b m unique size
  rw [← budget] at est
  refine le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) ?_) est
  apply common _ _ ns
  intro t ht
  rw [mul_comm]
  apply common _ _ nr
  intro l hl
  obtain ⟨N,he,hg',hf,hd⟩ := localData t ht l hl
  rw [← he,mul_comm]
  exact g.pair_dvd f hg' hf _ _ hd

#print axioms two_sided_replacement

end ProbeVolume
