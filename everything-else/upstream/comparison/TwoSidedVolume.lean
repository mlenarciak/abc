import ProbeVolume

/-!
Two-sided accounting for determinants. The integer assigned to a nonzero
entry is a row weight plus a column weight minus a column offset. The
offset allows a row contribution to be cancelled on a private column.
-/
namespace ProbeVolume

open Finset Matrix

variable {n : Type*} [DecidableEq n] [Fintype n]

structure Weights (n : Type*) where
  row : n → ℕ
  col : n → ℕ
  offset : n → ℕ

namespace Weights

def value (g : Weights n) : ℕ :=
  (∑ i, g.row i) + (∑ i, g.col i) - (∑ i, g.offset i)

def atCell (g : Weights n) (i j : n) : ℕ :=
  g.row i + g.col j - g.offset j

def valid (g : Weights n) (M : Matrix n n ℤ) : Prop :=
  ∀ i j, M i j ≠ 0 → g.offset j ≤ g.row i + g.col j

omit [DecidableEq n] in
lemma exact_value (g : Weights n) {M : Matrix n n ℤ} (hg : g.valid M)
    {σ : Equiv.Perm n} (live : ∀ i, M (σ i) i ≠ 0) :
    ∑ i, g.atCell (σ i) i = g.value := by
  have he : (∑ i, g.atCell (σ i) i) + (∑ i, g.offset i) =
      (∑ i, g.row i) + (∑ i, g.col i) := by
    rw [← sum_add_distrib, ← Equiv.sum_comp σ g.row, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    exact Nat.sub_add_cancel (hg _ _ (live i))
  unfold value
  omega

theorem divisibility (g : Weights n) {M : Matrix n n ℤ} (hg : g.valid M)
    (d : ℕ) (hh : ∀ i j, M i j ≠ 0 → (d:ℤ)^g.atCell i j ∣ M i j) :
    d^g.value ∣ M.det.natAbs := by
  rw [← Int.ofNat_dvd_left, Nat.cast_pow, det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  by_cases live : ∀ i, M (σ i) i ≠ 0
  · rw [← g.exact_value hg live, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hh _ _ (live i)
  push Not at live
  obtain ⟨i,hi⟩ := live
  rw [prod_eq_zero (f:=fun a => M (σ a) a) (mem_univ i) hi]
  exact dvd_zero _

theorem estimate (g h : Weights n) (M : Matrix n n ℤ)
    (hg : g.valid M) (hh : h.valid M) (a b m : ℕ)
    (unique : ∀ i j, M i j ≠ 0 → g.atCell i j + h.atCell i j ≤ 1)
    (size : ∀ i j, M i j ≠ 0 → (M i j).natAbs ≤
      m^g.atCell i j * a^h.atCell i j * b^(1-(g.atCell i j + h.atCell i j))) :
    M.det.natAbs ≤ (Fintype.card n).factorial *
      (m^g.value * a^h.value * b^(Fintype.card n - (g.value + h.value))) := by
  rw [det_apply']
  refine (Int.natAbs_sum_le ..).trans ?_
  rw [← Fintype.card_perm, ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun σ _ => ?_
  rw [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul]
  by_cases live : ∀ i, M (σ i) i ≠ 0
  · have he : (∑ i, (1 - (g.atCell (σ i) i + h.atCell (σ i) i))) +
        (g.value + h.value) = Fintype.card n := by
      rw [← g.exact_value hg live, ← h.exact_value hh live,
        ← sum_add_distrib, ← sum_add_distrib]
      simp only [Nat.sub_add_cancel (unique _ _ (live _)), sum_const, card_univ,
        smul_eq_mul, mul_one]
    change Int.natAbsHom (∏ i, M (σ i) i) ≤ _
    rw [map_prod]
    refine le_trans (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun i _ => size _ _ (live i))) ?_
    have he' : (∑ i, (1 - (g.atCell (σ i) i + h.atCell (σ i) i))) =
        Fintype.card n - (g.value + h.value) := by omega
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum, g.exact_value hg live, h.exact_value hh live, he']
  push Not at live
  obtain ⟨i,hi⟩ := live
  rw [prod_eq_zero (f:=fun a => M (σ a) a) (mem_univ i) hi]
  exact Nat.zero_le _

end Weights

/-- The good entries, weighted by g, see every local choice. The h entries
carry old costs, and the remaining nonzero entries can be expensive. -/
theorem two_sided {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (g h : Weights n) (M : Matrix n n ℤ) (nz : M.det ≠ 0)
    (hg : g.valid M) (hh : h.valid M) (a b m : ℕ)
    (unique : ∀ i j, M i j ≠ 0 → g.atCell i j + h.atCell i j ≤ 1)
    (size : ∀ i j, M i j ≠ 0 → (M i j).natAbs ≤
      m^g.atCell i j * a^h.atCell i j * b^(1-(g.atCell i j + h.atCell i j)))
    (localData : ∀ t ∈ s, ∃ N : Matrix n n ℤ, N.det = M.det ∧ g.valid N ∧
        ∀ i j, N i j ≠ 0 → (d t:ℤ)^g.atCell i j ∣ N i j) :
    s.lcm d ^ g.value ≤ (Fintype.card n).factorial *
      (m^g.value * a^h.value * b^(Fintype.card n - (g.value + h.value))) := by
  refine le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) ?_)
    (g.estimate h M hg hh a b m unique size)
  apply lcm_pow_dvd
  intro t ht
  obtain ⟨N,he,hg',hd⟩ := localData t ht
  rw [← he]
  exact g.divisibility hg' _ hd

#print axioms two_sided

end ProbeVolume
