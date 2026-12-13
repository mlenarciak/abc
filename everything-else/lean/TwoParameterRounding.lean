import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Two integer parameters and three signed sum records. For each label, the
individual error is bounded on a coarse grid. The three weighted errors
and one distinguished coordinate are matched on a finer grid.
-/

namespace TwoParameterRounding

open Finset

private noncomputable def bin {x : ℝ} (N J : ℕ) (hx : 0 ≤ x) (h : (N : ℝ)*x < J) : Fin J :=
  ⟨⌊(N : ℝ)*x⌋.toNat, by
    apply (Int.toNat_lt (Int.floor_nonneg.mpr (by positivity))).mpr
    apply Int.floor_lt.mpr
    simpa using h⟩

private lemma close {x y : ℝ} {N J : ℕ} (hN : 0 < N)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : (N : ℝ)*x < J) (hy' : (N : ℝ)*y < J)
    (h : bin N J hx hx' = bin N J hy hy') : |x-y| < 1 / (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he := congrArg (fun z : Fin J => (z.val : ℤ)) h
  have h1 := Int.floor_nonneg.mpr (show 0 ≤ (N : ℝ)*x by positivity)
  have h2 := Int.floor_nonneg.mpr (show 0 ≤ (N : ℝ)*y by positivity)
  simp only [bin, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at he
  have a := Int.floor_le ((N : ℝ)*x)
  have b := Int.lt_floor_add_one ((N : ℝ)*x)
  rw [he] at a b
  rw [abs_sub_lt_iff]
  constructor <;> apply (lt_div_iff₀ hn).mpr <;>
    linarith [Int.floor_le ((N : ℝ)*y), Int.lt_floor_add_one ((N : ℝ)*y)]

private lemma frac_limit (u : ℝ) {N : ℕ} (hN : 0 < N) : (N:ℝ) * Int.fract u < N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one u) hn

/-- The three multiplier differences, on X, B and C respectively. -/
def coeff (a b : ℤ) (j : Fin 3) : ℤ :=
  if j = 0 then a+b else if j = 1 then a else b

private lemma coeff_sub (a b c d : ℤ) (j : Fin 3) :
    coeff a b j - coeff c d j = coeff (a-c) (b-d) j := by
  unfold coeff
  split_ifs <;> ring

variable {ι : Type*} [Fintype ι]

theorem signed_records (s t : ι → ℝ) (side : ι → Fin 3) (pivot : ι)
    (K N M J : ℕ) (hN : 0 < N) (hM : 0 < M) (ht : ∀ i, 0 ≤ t i)
    (hJ : (M : ℝ) * (∑ i, t i) < J)
    (hcard : N ^ Fintype.card ι * (J^3*M) < K*K) :
    ∃ (a b : ℤ) (z : ι → ℤ),
      (a ≠ 0 ∨ b ≠ 0) ∧ |a| < K ∧ |b| < K ∧
      (∀ i, |coeff a b (side i) * s i - z i| < 1/(N:ℝ)) ∧
      (∀ j, |∑ i ∈ univ.filter (fun i => side i = j),
          t i * (coeff a b (side i) * s i - z i)| < 1/(M:ℝ)) ∧
      |coeff a b (side pivot) * s pivot - z pivot| < 1/(M:ℝ) := by
  classical
  let c := fun (x : Fin K × Fin K) (i : ι) =>
    (coeff x.1.val x.2.val (side i) : ℝ) * s i
  let D := fun (x : Fin K × Fin K) (i : ι) => Int.fract (c x i)
  let part := fun j => univ.filter (fun i => side i = j)
  let B := fun x j => ∑ i ∈ part j, t i * D x i
  have h0 : ∀ x j, 0 ≤ B x j :=
    fun x j => sum_nonneg fun i _ => mul_nonneg (ht _) (Int.fract_nonneg _)
  have h1 : ∀ x j, (M : ℝ)*B x j < J := by
    intro x j
    apply lt_of_le_of_lt _ hJ
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ i ∈ part j, t i := sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (Int.fract_lt_one (c x i)).le (ht i)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => ht i
  let record (x : Fin K × Fin K) : (ι → Fin N) × (Fin 3 → Fin J) × Fin M :=
    (fun i => bin N N (Int.fract_nonneg (c x i)) (frac_limit _ hN),
     fun j => bin M J (h0 x j) (h1 x j),
     bin M M (Int.fract_nonneg (c x pivot)) (frac_limit _ hM))
  have hc : Fintype.card ((ι → Fin N) × (Fin 3 → Fin J) × Fin M) <
      Fintype.card (Fin K × Fin K) := by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hcard
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt record hc
  let a := (x.1.val : ℤ) - y.1.val
  let b := (x.2.val : ℤ) - y.2.val
  let z := fun i => ⌊c x i⌋ - ⌊c y i⌋
  have hd : ∀ i, (coeff a b (side i) : ℝ) * s i - z i = D x i - D y i := by
    intro i
    dsimp only [a, b, z, D, c, Int.fract]
    rw [← coeff_sub, Int.cast_sub, Int.cast_sub]
    ring
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hxy
    dsimp [a, b] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  refine ⟨a, b, z, hn, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a]
    rw [abs_sub_lt_iff]
    omega
  · dsimp [b]
    rw [abs_sub_lt_iff]
    omega
  · intro i
    rw [hd]
    exact close hN (Int.fract_nonneg (c x i)) (Int.fract_nonneg (c y i))
      (frac_limit _ hN) (frac_limit _ hN) (congrFun (congrArg Prod.fst he) i)
  · intro j
    simp only [hd, mul_sub, sum_sub_distrib]
    exact close hM (h0 x j) (h0 y j) (h1 x j) (h1 y j)
      (congrFun (congrArg (fun p => p.2.1) he) j)
  · rw [hd]
    exact close hM (Int.fract_nonneg (c x pivot)) (Int.fract_nonneg (c y pivot))
      (frac_limit _ hM) (frac_limit _ hM) (congrArg (fun p => p.2.2) he)

/-- Reorient the parameters to make the distinguished side positive.
If their sum vanishes one can first interchange X and B and negate C.
The final sign is common to all three entries. -/
theorem orient (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ (L u v σ : ℤ), 0 < L ∧ L = u+v ∧ (σ = 1 ∨ σ = -1) ∧
      ((L = σ*(a+b) ∧ u = σ*a ∧ v = σ*b) ∨
       (L = σ*a ∧ u = σ*(a+b) ∧ v = -(σ*b))) := by
  rcases lt_trichotomy (a+b) 0 with h | h | h
  · refine ⟨-(a+b), -a, -b, -1, by omega, by omega, .inr rfl, .inl ?_⟩
    simp
  · by_cases ha : a < 0
    · refine ⟨-a, 0, b, -1, by omega, by omega, .inr rfl, .inr ?_⟩
      simp [h]
    · refine ⟨a, 0, -b, 1, by omega, by omega, .inl rfl, .inr ?_⟩
      simp [h]
  · exact ⟨a+b, a, b, 1, h, rfl, .inl rfl, .inl (by simp)⟩

/-- After fixing the slope by the distinguished denominator prime, the
two finite allowances have opposite corrections. -/
theorem tilted_costs (a b d₀ e₀ d e r : ℝ) (he₀ : e₀ ≠ 0) :
    let slope := d₀/e₀ - (a+b)*r
    let Δ := (d₀ - b*r*e₀)/e₀
    d₀ - slope*e₀ = (a+b)*r*e₀ ∧
    d + slope*e = (d - a*r*e) + Δ*e ∧
    d - slope*e = (a+b)*r*e + (d - b*r*e) - Δ*e := by
  dsimp only
  constructor
  · rw [sub_mul, div_mul_cancel₀ _ he₀]
    ring
  · rw [sub_div, mul_div_cancel_right₀ _ he₀]
    constructor <;> ring

/-- Signed allowance for vertical column differences. -/
theorem vertical (K m b q n N j F z : ℝ)
    (hj : 0 ≤ j) (hn : j ≤ n) (hm : q*j ≤ m) (hN : m ≤ N)
    (hq : 0 ≤ q) :
    (K-m-b)*F + j*z ≤
      (K-b)*F + N*max (-F) 0 + n*max (z-q*F) 0 := by
  have hh : m-q*j ≤ N := by linarith [mul_nonneg hq hj]
  have h1 := (mul_le_mul_of_nonneg_left (le_max_left (-F) 0) (sub_nonneg.mpr hm)).trans
    (mul_le_mul_of_nonneg_right hh (le_max_right (-F) 0))
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (z-q*F) 0) hj
  have h3 := mul_le_mul_of_nonneg_right hn (le_max_right (z-q*F) 0)
  linarith only [h1,h2,h3]

end TwoParameterRounding
