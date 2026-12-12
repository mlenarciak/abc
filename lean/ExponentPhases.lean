import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A short simultaneous return with a prescribed nonzero character.

Divide the integer conclusion by M = N q |D| to obtain representatives
of absolute value below 1/N and a character of absolute value at least
1/(N q). In the application D is the cross-multiplied difference between
the two arithmetic means.
-/

namespace ExponentPhases

private theorem close {x y d : ℤ} (hd : 0 < d) (he : x / d = y / d) :
    |x - y| < d := by
  have ha := Int.ediv_mul_le x hd.ne'
  have hb := Int.ediv_mul_le y hd.ne'
  have hc := Int.lt_ediv_add_one_mul_self x hd
  have ht := Int.lt_ediv_add_one_mul_self y hd
  rw [he] at ha hc
  rw [abs_sub_lt_iff]
  constructor <;> linarith

private def bin {N : ℕ} (hN : 0 < N) (d : ℤ) (hd : 0 < d) (z : ℤ) : Fin N :=
  let v := z % ((N : ℤ) * d)
  have hp : (0 : ℤ) < N := by omega
  have h0 := Int.ediv_nonneg (Int.emod_nonneg z (mul_pos hp hd).ne') hd.le
  have h1 : v / d < (N : ℤ) := (Int.ediv_lt_iff_lt_mul hd).mpr
    (Int.emod_lt_of_pos z (mul_pos hp hd))
  ⟨(v / d).toNat, by dsimp [v] at *; omega⟩

private theorem bin_close {N : ℕ} (hN : 0 < N) (d : ℤ) (hd : 0 < d) (x y : ℤ)
    (he : bin hN d hd x = bin hN d hd y) :
    |x % ((N : ℤ)*d) - y % ((N : ℤ)*d)| < d := by
  apply close hd
  have hp : (0 : ℤ) < N := by omega
  have ha := Int.ediv_nonneg (Int.emod_nonneg x (mul_pos hp hd).ne') hd.le
  have hb := Int.ediv_nonneg (Int.emod_nonneg y (mul_pos hp hd).ne') hd.le
  have ht := congrArg Fin.val he
  simp only [bin] at ht
  omega

variable {ι : Type*} [Fintype ι]

theorem short_return (N q : ℕ) (hN : 0 < N) (hq : 0 < q)
    (hcard : N ^ Fintype.card ι < N*q) (w e : ι → ℤ)
    (D : ℤ) (hD : D = ∑ i, w i * e i) (hne : D ≠ 0) :
    ∃ (a : ℤ) (u : ι → ℤ),
      (∀ i, |u i| < (q : ℤ)*|D|) ∧
      (∀ i, ((N : ℤ) * ((q : ℤ)*|D|)) ∣ a * e i - u i) ∧
      |D| ≤ |∑ i, w i * u i| := by
  classical
  let d : ℤ := (q : ℤ)*|D|
  let M : ℤ := N*d
  have hd : 0 < d := mul_pos (by omega) (abs_pos.mpr hne)
  let box : Fin (N*q) → ι → Fin N :=
    fun a i => bin hN d hd ((a.val : ℤ) * e i)
  have hc : Fintype.card (ι → Fin N) < Fintype.card (Fin (N*q)) := by
    simpa [Fintype.card_pi] using hcard
  obtain ⟨a, b, hab, hs⟩ := Fintype.exists_ne_map_eq_of_card_lt box hc
  let u := fun i => ((a.val : ℤ) * e i) % M - ((b.val : ℤ) * e i) % M
  let t := (a.val : ℤ) - b.val
  have hm : ∀ i, M ∣ t * e i - u i := by
    intro i
    refine ⟨(a.val * e i) / M - (b.val * e i) / M, ?_⟩
    simp only [t, u, Int.emod_def]
    ring
  refine ⟨t, u, fun i => bin_close hN d hd _ _ (congrFun hs i), hm, ?_⟩
  have hh : M ∣ t * D - ∑ i, w i * u i := by
    rw [hD, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [mul_left_comm t, ← mul_sub]
    exact dvd_mul_of_dvd_right (hm i) _
  have hp : |t * D| < M := by
    have hg : |t| < (↑(N*q) : ℤ) := by
      dsimp [t]
      rw [abs_sub_lt_iff]
      omega
    rw [abs_mul]
    have hu := mul_lt_mul_of_pos_right hg (abs_pos.mpr hne)
    simpa only [M, d, Nat.cast_mul, mul_assoc] using hu
  have hn : ∑ i, w i * u i ≠ 0 := by
    intro he
    rw [he, sub_zero, ← dvd_abs] at hh
    have ht : t ≠ 0 := by
      have ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      dsimp [t]
      omega
    exact (not_le_of_gt hp) (Int.le_of_dvd (abs_pos.mpr (mul_ne_zero ht hne)) hh)
  apply Int.le_of_dvd (abs_pos.mpr hn)
  rw [dvd_abs]
  have h₁ : |D| ∣ M := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h₂ : |D| ∣ t * D := (abs_dvd _ _).mpr (dvd_mul_left _ _)
  have h₃ := dvd_sub h₂ (dvd_trans h₁ hh)
  rwa [sub_sub_cancel] at h₃

end ExponentPhases
