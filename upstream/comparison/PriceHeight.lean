module

public import PriceMinors
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Minors

open Matrix Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K I m n : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype m] [Fintype n]

local notation "up" => algebraMap (𝓞 K) K


private lemma finite_control (q : I → ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (u : I → ℕ) (x : 𝓞 K)
    (hd : ∀ i, (q i:𝓞 K)^(u i) ∣ x) (v : FinPlace K) :
    v.abv (up x) ≤ v.abv ((↑(∏ i, q i ^ u i)):K) := by
  classical
  rw [Nat.cast_prod,map_prod]
  have hu (i : I) (hn : v.resPrime.val ≠ q i) : v.abv (↑(q i ^ u i : ℕ)) = 1 := by
    rw [Nat.cast_pow,map_pow,← map_natCast up]
    have h : v.abv (up (q i))=1 := (v.abv_eq_one_iff _).mpr
      (fun hi => hn ((v.prime_mem_iff _ (hq i)).mp hi))
    rw [h,one_pow]
  by_cases hh : ∃ i, v.resPrime.val=q i
  · obtain ⟨i,hi⟩ := hh
    rw [prod_eq_single_of_mem i (mem_univ i)
      (fun j _ hj => hu j (fun he => hj (hinj (he.symm.trans hi))))]
    obtain ⟨z,hz⟩ := hd i
    rw [hz,map_mul,map_pow,map_natCast,map_mul,Nat.cast_pow]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one z)
  · rw [prod_eq_one (fun i _ => hu i (fun hi => hh ⟨i,hi⟩))]
    exact v.abv_le_one x

/-- All rational prime powers dividing one nonzero algebraic integer
are paid for by a single archimedean bound, with no field degree factor. -/
public theorem many_divisors (q : I → ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (u : I → ℕ) (x : 𝓞 K) (hx : up x ≠ 0)
    (hd : ∀ i, (q i:𝓞 K)^(u i) ∣ x) (b : ℝ)
    (hb : ∀ w : InfinitePlace K, w (up x) ≤ exp b) :
    ∑ i, u i * log (q i) ≤ b := by
  let M := ∏ i, q i^u i
  have he : log (M:ℝ) = ∑ i, u i * log (q i) := by
    have hh (i : I) : (0:ℝ) < q i := Nat.cast_pos.mpr (hq i).pos
    unfold M
    rw [Nat.cast_prod,log_prod (fun i _ => by
      rw [Nat.cast_pow]; exact (pow_pos (hh i) _).ne')]
    simp only [Nat.cast_pow,log_pow]
  suffices 0 ≤ 0 + (b - log M) by linarith only [he,this]
  refine (Gauge.hasMean_log (P:=Place K) (up x)).le
    ((Gauge.hasMean_log (M:K)).add (Gauge.hasMean_arch _)) ?_
  rintro (w|v)
  · rw [Gauge.arch_eq (by simp)]
    change log (w (up x)) ≤ log (w (M:K)) + _
    rw [w.map_natCast,add_sub_cancel]
    exact (log_le_iff_le_exp (w.val.pos hx)).mpr (hb w)
  · rw [Gauge.arch_eq_zero (by simp),add_zero]
    exact log_le_log (v.abv.pos hx) (finite_control q hinj hq u x hd v)

@[expose] public def rk (A : Matrix m n (𝓞 K)) : ℕ :=
  (A.map up).rank

omit [NumberField K] in
private lemma arch_control {r : ℕ} (hr : 0 < r) (C : Matrix (Fin r) (Fin r) (𝓞 K))
    (b : ℝ) (hb : ∀ w : InfinitePlace K, ∀ i j, w (up (C i j)) ≤ exp b)
    (w : InfinitePlace K) : w (up C.det) ≤ exp (r*(b+log r)) := by
  have hh := Matrix.det_le (A:=C.map up) (abv:=w.val) (x:=exp b) (hb w)
  erw [← RingHom.map_det] at hh
  rw [Fintype.card_fin,nsmul_eq_mul] at hh
  refine hh.trans ?_
  rw [mul_add,exp_add,mul_comm (exp (r*b)),exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow r) (by positivity)

/-- Integrated fractional rank loss of any matrix across arbitrarily many
distinct rational congruences. No size hypothesis is made on replacements. -/
public theorem rank_loss (q : I → ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (A : Matrix m n (𝓞 K))
    (B : I → Matrix m n (𝓞 K)) (ha : 0 < rk A)
    (hc : ∀ i j k, (q i:𝓞 K) ∣ A j k - B i j k)
    (b : ℝ) (hb : ∀ w : InfinitePlace K, ∀ j k, w (up (A j k)) ≤ exp b) :
    ∑ i, ((rk A - rk (B i) : ℕ) : ℝ) * log (q i) ≤ rk A * (b + log (rk A)) := by
  obtain ⟨f,g,hfg⟩ := ((A.map up).le_rank_iff_minor (rk A)).mp le_rfl
  let C := A.submatrix f g
  have hh : up C.det ≠ 0 := by
    rw [RingHom.map_det]
    exact hfg
  exact many_divisors q hinj hq _ C.det hh
    (fun i => minor_dvd up RingOfIntegers.coe_injective A (B i) _ (hc i) f g)
    _ (arch_control ha C b (fun w j k => hb w (f j) (g k)))

#print axioms rank_loss
end ABCHeight.Minors
