import JointMultiplier
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The integer threshold here is derived from the finite clipped count.
   The comparison and dyadic decoding are as in Effective/Search. -/

namespace ABCHeight.Joint

open Real TwoNorms.Benchmark OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

variable {p q : ℕ} {t : RawTriple}

/-- Rational exponent p/q. Retain the full ceiling before forming the tower. -/
def searchIndex (p q : ℕ) :=
  max 38 ((3988764*q + 3762214*p + 1000000*p - 1) / (1000000*p))

def searchLimit (p q : ℕ) := 3 ^ tower (searchIndex p q)

def maximizers (p q : ℕ) : List RawTriple :=
  let cs := candidates (searchLimit p q)
  cs.filter (fun t => cs.all (fun u => compareLE p q u t))

def bestPower (p q : ℕ) : ℕ × ℕ := powerCode p q ((maximizers p q).headD (1,1,2))

private lemma ceil_div_eq (n : ℕ) (hp : 0 < p) :
    ⌈(n : ℝ) / p⌉₊ = (n + p - 1) / p := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀' (by positivity), ← Nat.cast_mul, Nat.cast_le,
    ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hp]

theorem index_eq (hp : 0 < p) (hq : 0 < q) :
    searchIndex p q = powerIndex ((p:ℝ) / q) := by
  have hh : 3.988764 / ((p:ℝ)/q / (1 + (p:ℝ)/q)) - 0.22655 =
      ((3988764*q + 3762214*p:ℕ):ℝ) / ((1000000*p:ℕ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [searchIndex,powerIndex,index,hh,ceil_div_eq _ (by positivity)]

theorem searchLimit_eq (hp : 0 < p) (hq : 0 < q) :
    searchLimit p q = limit ((p:ℝ)/q) := by
  rw [searchLimit,limit,index_eq hp hq]

private lemma den_pos (p q : ℕ) (t : RawTriple) : 0 < (powerCode p q t).2 :=
  pow_pos (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos) _

lemma pow_ratio (p : ℕ) (hq : 0 < q) (t : RawTriple) :
    ratio ((p : ℝ) / q) t ^ q =
      ((powerCode p q t).1 : ℝ) / (powerCode p q t).2 := by
  have h : (1 + (p : ℝ) / q) * q = ((p + q : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  simp only [ratio, powerCode, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    h, Real.rpow_natCast, Nat.cast_pow]

private lemma ratio_nonneg (δ : ℝ) (t : RawTriple) : 0 ≤ ratio δ t :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exact comparison using q-th powers (in particular, ties are detectable). -/
theorem compareLE_iff (p : ℕ) (hq : 0 < q) (t u : RawTriple) :
    compareLE p q t u = true ↔ ratio ((p : ℝ) / q) t ≤ ratio ((p : ℝ) / q) u := by
  have hden (v : RawTriple) : 0 < ((powerCode p q v).2 : ℝ) :=
    Nat.cast_pos.mpr (den_pos p q v)
  rw [← pow_le_pow_iff_left₀ (ratio_nonneg _ _) (ratio_nonneg _ _) hq.ne',
    pow_ratio _ hq, pow_ratio _ hq, div_le_div_iff₀ (hden _) (hden _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact decide_eq_true_iff

theorem mem_maximizers (hp : 0 < p) (hq : 0 < q) :
    t ∈ maximizers p q ↔ Admissible t ∧ ratio ((p:ℝ)/q) t = optimum ((p:ℝ)/q) := by
  have hδ : 0 < (p:ℝ)/q := by positivity
  simp only [maximizers,searchLimit_eq hp hq,List.mem_filter,List.all_eq_true,mem_finite_list,
    compareLE_iff _ hq]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨u,hu,e⟩ := (greatest hδ).1
    refine ⟨ht.1,(global_upper hδ ht.1).antisymm ?_⟩
    rw [← e]
    exact h u hu
  · rintro ⟨ht,e⟩
    exact ⟨localize hδ ht e,fun _ hu => (global_upper hδ hu.1).trans_eq e.symm⟩

theorem maximizers_ne_nil (hp : 0 < p) (hq : 0 < q) : maximizers p q ≠ [] := by
  obtain ⟨t,ht,e⟩ := (greatest (show 0 < (p:ℝ)/q by positivity)).1
  exact List.ne_nil_of_mem ((mem_maximizers hp hq).mpr ⟨ht.1,e⟩)

/-- Dyadic decoding by an integer nth root of a floor. -/
theorem dyadic_eq (hq : 0 < q) (v : ℕ × ℕ) (hv : 0 < v.2)
    {x : ℝ} (hx : 0 ≤ x) (e : x ^ q = (v.1 : ℝ) / v.2) (n : ℕ) :
    dyadic q v n = ⌊x * 2 ^ n⌋₊ := by
  refine eq_of_forall_le_iff fun k => ?_
  have h : 0 ≤ x * 2 ^ n := by positivity
  rw [dyadic, Nat.le_nthRoot_iff hq.ne', Nat.le_div_iff_mul_le hv, Nat.le_floor_iff h,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h hq.ne', mul_pow, e,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_cast

/-- `bestPower` exactly represents the optimum. -/
theorem bestPower_spec (hp : 0 < p) (hq : 0 < q) :
    let δ := (p : ℝ) / q
    let v := bestPower p q
    0 < v.2 ∧
    optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
    optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
    ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊ := by
  intro δ v
  let t := (maximizers p q).headD (1, 1, 2)
  have ht : t ∈ maximizers p q := by
    dsimp only [t]
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (maximizers_ne_nil hp hq)]
    exact List.head_mem _
  have hv : 0 < v.2 := den_pos p q t
  have e : optimum δ ^ q = (v.1 : ℝ) / v.2 := by
    rw [← ((mem_maximizers hp hq).mp ht).2]
    exact pow_ratio p hq t
  have hopt : 0 ≤ optimum δ := by rw [← ((mem_maximizers hp hq).mp ht).2]; exact ratio_nonneg _ _
  refine ⟨hv, e, ?_, dyadic_eq hq v hv hopt e⟩
  rw [← e, Real.pow_rpow_inv_natCast hopt hq.ne']

#print axioms index_eq
#print axioms searchLimit_eq
#print axioms mem_maximizers
#print axioms bestPower_spec

end ABCHeight.Joint
