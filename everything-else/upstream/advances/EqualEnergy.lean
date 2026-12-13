module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Large equal-energy sets give an exact common label in a tensor power.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Tilt.Sphere

open Real Finset
open scoped Classical

variable {N n : ℕ}

abbrev Words (N n : ℕ) := Fin n → Fin (N+1)

def energy (x : Words N n) := ∑ j, (x j).val ^ 2

def label (x : Words N n) : Fin (n*N^2+1) :=
  ⟨energy x, Nat.lt_succ_of_le (calc
    _ ≤ ∑ _j : Fin n, N^2 := Finset.sum_le_sum fun j _ =>
      Nat.pow_le_pow_left (Nat.le_of_lt_succ (x j).isLt) _
    _ = _ := by simp)⟩

theorem shell (N n : ℕ) : ∃ S : Finset (Words N n),
    ((N:ℝ)+1)^n ≤ (#S:ℝ)*(n*(N:ℝ)^2+1) ∧
    ∀ x ∈ S, ∀ y ∈ S, energy x = energy y := by
  let m := ((N:ℝ)+1)^n/(n*(N:ℝ)^2+1)
  have he : Fintype.card (Fin (n*N^2+1)) • m ≤ (Fintype.card (Words N n):ℝ) := by
    rw [nsmul_eq_mul, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    dsimp [m]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card
    (label (N := N) (n := n)) he
  refine ⟨univ.filter (fun x => label x = b), (div_le_iff₀ (by positivity)).mp hb, ?_⟩
  intro x hx y hy
  exact congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem identical {I : Type} [Fintype I] (x : I → Words N n) (y : Words N n)
    (he : ∀ i, energy (x i) = energy y)
    (hs : ∀ j, Fintype.card I * (y j).val ≤ ∑ i, (x i j).val) :
    ∀ i, x i = y := by
  let a (i : I) (j : Fin n) : ℝ := ((x i j).val : ℝ)
  let b (j : Fin n) : ℝ := ((y j).val : ℝ)
  have he' (i : I) : ∑ j, (a i j)^2 = ∑ j, (b j)^2 := by
    unfold a b
    simpa only [energy,Nat.cast_sum,Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℝ) (he i)
  have hs' (j : Fin n) : Fintype.card I * b j ≤ ∑ i, a i j := by
    unfold a b
    exact_mod_cast hs j
  have hh (j : Fin n) :
      ∑ i, (a i j - b j)^2 ≤ ∑ i, ((a i j)^2 - (b j)^2) := by
    have hu := mul_le_mul_of_nonneg_right (hs' j) (show 0 ≤ b j by unfold b; positivity)
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_univ]
    linarith only [hu]
  have hs₀ : ∑ j, ∑ i, (a i j - b j)^2 ≤ 0 := by
    refine le_trans (Finset.sum_le_sum (fun j _ => hh j)) ?_
    rw [Finset.sum_comm]
    simp [Finset.sum_sub_distrib, he']
  intro i
  funext j
  have hp : (a i j - b j)^2 ≤ ∑ j', ∑ i', (a i' j' - b j')^2 := by
    refine le_trans (Finset.single_le_sum (f := fun i' => (a i' j - b j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) ?_
    exact Finset.single_le_sum (f := fun j' => ∑ i', (a i' j' - b j')^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
  have heq : a i j = b j := by nlinarith only [hp.trans hs₀]
  apply Fin.ext
  unfold a b at heq
  exact_mod_cast heq

/-- Polynomial losses have zero rate. An elementary choice of square powers
allows us to avoid any limit exchange. -/
theorem remove_poly {N : ℕ} {w h : ℝ} (hw : 0 ≤ w)
    (hs : ∀ n : ℕ, w * (n * log ((N:ℝ)+1) - log (n*(N:ℝ)^2+1)) ≤ n*h) :
    w * log ((N:ℝ)+1) ≤ h := by
  by_contra! h'
  let d := w * log ((N:ℝ)+1) - h
  have hd : 0 < d := sub_pos.mpr h'
  obtain ⟨m, hm⟩ := exists_nat_gt (2*w*N/d)
  have hm' : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  have hx : 2*w*N < m*d := (div_lt_iff₀ hd).mp hm
  have hl : log ((m:ℝ)^2 * (N:ℝ)^2 + 1) ≤ 2*m*N := by
    refine le_trans (log_le_log (by positivity) (show (m:ℝ)^2*(N:ℝ)^2+1 ≤
      ((m:ℝ)*N+1)^2 by nlinarith [show 0 ≤ (m:ℝ)*N by positivity])) ?_
    rw [log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)*N+1)]
  have he := hs (m^2)
  push_cast at he
  have hf := mul_lt_mul_of_pos_left hx hm'
  unfold d at hf
  linarith only [he, hf, mul_le_mul_of_nonneg_left hl hw]

end ABCHeight.Tilt.Sphere
