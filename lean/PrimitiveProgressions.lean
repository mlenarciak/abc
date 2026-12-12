import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

/-!
The two progressions and the summation over squarefree divisors.
The local and height estimates are separate written proofs.
-/

namespace PrimitiveProgressions

def centers (a q N : ℕ) : Finset ℕ :=
  (range N).image (fun i => q*i) ∪
  (range (2*N-1)).image (fun i => a+q*i)

def doubleSum (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ S).image (fun x => x.1 + x.2)

def pairs (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun t => p ≤ t ∧ t-p ∈ S)

theorem centers_card (a q N : ℕ) : (centers a q N).card ≤ 3*N := by
  unfold centers
  refine le_trans (card_union_le _ _) ?_
  have h := Nat.add_le_add (card_image_le (s := range N) (f := fun i => q*i))
    (card_image_le (s := range (2*N-1)) (f := fun i => a+q*i))
  simp only [card_range] at h
  omega

theorem centers_size {a q N Y x : ℕ} (h : a+q*(N-1) ≤ Y)
    (hx : x ∈ centers a q N) : x ≤ 2*Y := by
  unfold centers at hx
  rcases mem_union.mp hx with hx | hx <;>
      rcases mem_image.mp hx with ⟨i,hi,rfl⟩ <;> rw [mem_range] at hi
  · have := Nat.mul_le_mul_left q (show i ≤ N-1 by omega)
    omega
  · have hg := Nat.mul_le_mul_left q (show i ≤ (N-1)+(N-1) by omega)
    rw [Nat.mul_add] at hg
    omega

theorem center_labels {a q N x : ℕ} (hx : x ∈ centers a q N) :
    ∃ b i : ℕ, b ≤ 1 ∧ i < 2*N ∧ x = b*a+q*i := by
  unfold centers at hx
  rcases mem_union.mp hx with hx | hx <;>
      rcases mem_image.mp hx with ⟨i,hi,rfl⟩ <;> rw [mem_range] at hi
  · exact ⟨0,i, by decide, by omega, by simp⟩
  · exact ⟨1,i, by decide, by omega, by simp⟩

theorem doubleSum_card (a q N : ℕ) :
    (doubleSum (centers a q N)).card ≤ 12*N := by
  let S := (range 3 ×ˢ range (4*N)).image (fun u => u.1*a+q*u.2)
  have hc : doubleSum (centers a q N) ⊆ S := by
    intro x hx
    rcases mem_image.mp hx with ⟨⟨u,v⟩,h,rfl⟩
    simp only [mem_product] at h
    obtain ⟨b,i,hb,hi,hu⟩ := center_labels h.1
    obtain ⟨c,j,hc,hj,hv⟩ := center_labels h.2
    refine mem_image.mpr ⟨(b+c,i+j), ?_, ?_⟩
    · simp only [mem_product,mem_range]
      constructor <;> omega
    · change (b+c)*a+q*(i+j) = u+v
      rw [hu,hv]
      ring
  apply le_trans (card_le_card hc)
  apply le_trans card_image_le
  rw [card_product,card_range,card_range]
  omega

theorem target_count {a q N j : ℕ} (hj : j < N) (hq : 0 < q) :
    N ≤ (pairs (centers a q N) (a+q*j)).card := by
  let f (i : ℕ) := a+q*(i+j)
  have h : (range N).image f ⊆ pairs (centers a q N) (a+q*j) := by
    intro x hx
    rcases mem_image.mp hx with ⟨i,hi,rfl⟩
    rw [mem_range] at hi
    refine mem_filter.mpr ⟨mem_union.mpr (.inr ?_), ?_, ?_⟩
    · exact mem_image.mpr ⟨i+j, mem_range.mpr (by omega), rfl⟩
    · unfold f
      rw [Nat.mul_add]
      omega
    · refine mem_union.mpr (.inl (mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩))
      unfold f
      rw [Nat.mul_add]
      omega
  have hf : Function.Injective f := by
    intro x y he
    unfold f at he
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he))
  have g := card_le_card h
  rw [card_image_of_injective _ hf,card_range] at g
  exact g

theorem progression_fraction {a q N j : ℕ} (hj : j < N) (hq : 0 < q) :
    (centers a q N).card ≤ 3*(pairs (centers a q N) (a+q*j)).card :=
  (centers_card a q N).trans (Nat.mul_le_mul_left 3 (target_count hj hq))

theorem product_budget (k : ℕ) {Y J S ρ A L : ℝ} (hS : 0 < S)
    (hA : 0 ≤ A) (hr : 0 ≤ ρ) (hrho : Y * ρ^(k+1) * A = J*S)
    (hL : Y * ρ ≤ L*S) : J ≤ L*ρ^k*A := by
  apply le_of_mul_le_mul_right _ hS
  calc
    J*S = Y*ρ*(ρ^k*A) := by rw [← hrho,pow_succ]; ring
    _ ≤ L*S*(ρ^k*A) := mul_le_mul_of_nonneg_right hL (mul_nonneg (pow_nonneg hr _) hA)
    _ = _ := by ring

noncomputable def cost (p : ℕ) : ℝ := ((p-1 : ℕ) : ℝ)⁻¹

/-- Euler's product for n/φ(n), expanded over prime subsets. -/
theorem totient_weight {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient =
      ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, cost p := by
  rw [← Finset.prod_one_add]
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : 1 < p :=
    (Nat.prime_of_mem_primeFactors h).one_lt
  have hq : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p-1 : ℕ) : ℝ) := by
    refine prod_pos fun p h => ?_
    exact_mod_cast Nat.sub_pos_of_lt (hp p h)
  have hprod :
      ∏ p ∈ n.primeFactors, (1 + cost p) =
      (∏ p ∈ n.primeFactors, (p : ℝ)) / ∏ p ∈ n.primeFactors, ((p-1 : ℕ) : ℝ) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p h
    have hu := hp p h
    have hn0 : (0 : ℝ) < (p : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast hu)
    unfold cost
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
    ring
  rw [hprod,div_eq_div_iff hφ.ne' hq.ne', mul_comm _ (n.totient : ℝ)]
  have hw := congrArg (fun u : ℕ => (u : ℝ)) (Nat.totient_mul_prod_primeFactors n).symm
  simpa only [Nat.cast_mul, Nat.cast_prod] using hw

/-- Reindex the expansion over a common set of prime divisors. -/
theorem sum_reorder (I P : Finset ℕ) (B : ℕ → ℝ)
    (hi : ∀ n ∈ I, 0 < n) (hp : ∀ n ∈ I, n.primeFactors ⊆ P) :
    (∑ n ∈ I, ((n : ℝ) / n.totient) * B n) =
    ∑ S ∈ P.powerset, (∏ p ∈ S, cost p) *
      ∑ n ∈ I with S ⊆ n.primeFactors, B n := by
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := P.powerset)]
  apply sum_congr rfl
  intro n hn
  rw [totient_weight (hi n hn), sum_mul, ← Finset.sum_filter]
  have h : P.powerset.filter (fun S => S ⊆ n.primeFactors) = n.primeFactors.powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun hs => ⟨hs.trans (hp n hn), hs⟩⟩
  rw [h]

/-- Any multiplicative bound on the divisibility subsums now costs
a finite Euler product, independently of the size of I. -/
theorem weighted_sum (I P : Finset ℕ) (B R : ℕ → ℝ) (M : ℝ)
    (hi : ∀ n ∈ I, 0 < n) (hp : ∀ n ∈ I, n.primeFactors ⊆ P)
    (hB : ∀ S ∈ P.powerset,
      (∑ n ∈ I with S ⊆ n.primeFactors, B n) ≤ M * ∏ p ∈ S, R p) :
    (∑ n ∈ I, ((n : ℝ) / n.totient) * B n) ≤
      M * ∏ p ∈ P, (1 + cost p * R p) := by
  rw [sum_reorder I P B hi hp, prod_one_add, mul_sum]
  apply Finset.sum_le_sum
  intro S hs
  rw [prod_mul_distrib, mul_left_comm M]
  apply mul_le_mul_of_nonneg_left (hB S hs)
  exact Finset.prod_nonneg (fun p _ => by unfold cost; positivity)

/-- For R(p) = D/√p, the finite products are bounded uniformly in P. -/
theorem euler_bound (P : Finset ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) (hD : 0 ≤ D) :
    (∏ p ∈ P, (1 + cost p * (D / Real.sqrt p))) ≤
      Real.exp (2 * D * ∑' n : ℕ, 1 / (n : ℝ) ^ (3/2 : ℝ)) := by
  let v (n : ℕ) := 1 / (n : ℝ) ^ (3/2 : ℝ)
  have hs : Summable v := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h (p : ℕ) (hp : p ∈ P) : cost p * (D / Real.sqrt p) ≤ 2 * D * v p := by
    have hu := hP p hp
    have hv : (2 : ℝ) ≤ p := by exact_mod_cast hu
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp2 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    have hid : (p : ℝ) ^ (3/2 : ℝ) = p * Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1+1/2 by norm_num,
        Real.rpow_add hp0, Real.rpow_one]
    unfold v cost
    rw [Nat.cast_sub (by omega), Nat.cast_one, hid]
    field_simp
    nlinarith
  apply le_trans (Real.prod_one_add_le_exp_sum P
    (f := fun p => cost p * (D / Real.sqrt p)) (fun p => by unfold cost; positivity))
  apply Real.exp_le_exp.mpr
  apply le_trans (Finset.sum_le_sum h)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum P (fun n _ => by unfold v; positivity))
    (by positivity)

/-- The exception count from one lower bound per exceptional index
and upper bounds on sums with prescribed prime divisors. -/
theorem count_exceptions (I P : Finset ℕ) (B : ℕ → ℝ) (N c M D : ℝ)
    (hi : ∀ n ∈ I, 0 < n) (hp : ∀ n ∈ I, n.primeFactors ⊆ P)
    (hP : ∀ p ∈ P, 2 ≤ p) (hD : 0 ≤ D) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hN : ∀ n ∈ I, N ≤ (n : ℝ)) (hmin : ∀ n ∈ I, c * n.totient ≤ B n)
    (hB : ∀ S ∈ P.powerset,
      (∑ n ∈ I with S ⊆ n.primeFactors, B n) ≤ M * ∏ p ∈ S, D / Real.sqrt p) :
    (I.card : ℝ) * (N*c) ≤
      M * Real.exp (2 * D * ∑' n : ℕ, 1 / (n : ℝ) ^ (3/2 : ℝ)) := by
  have hw := weighted_sum I P B (fun p => D / Real.sqrt p) M hi hp hB
  apply le_trans _ (hw.trans (mul_le_mul_of_nonneg_left (euler_bound P D hP hD) hM))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n hn
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (hi n hn)
  calc
    N*c ≤ (n : ℝ)*c := mul_le_mul_of_nonneg_right (hN n hn) hc
    _ = ((n : ℝ) / n.totient) * (c * n.totient) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmin n hn) (by positivity)

/-- The integer expansion used at ramified primes, by Vandermonde's identity.
Every source index μ + ij.2 on the right is at most μ + ν. -/
theorem binomial_product (c μ ν : ℕ) :
    c.choose μ * c.choose ν =
      ∑ ij ∈ antidiagonal ν,
        c.choose (μ + ij.2) * ((μ + ij.2).choose μ * μ.choose ij.1) := by
  by_cases h : μ ≤ c
  · have hc : c.choose ν =
        ∑ ij ∈ antidiagonal ν, μ.choose ij.1 * (c-μ).choose ij.2 := by
      rw [← Nat.add_choose_eq, Nat.add_sub_of_le h]
    rw [hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    rw [← mul_assoc (c.choose (μ + ij.2)),
      Nat.choose_mul (Nat.le_add_right μ ij.2), Nat.add_sub_cancel_left]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : c < μ), zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro ij _
    rw [Nat.choose_eq_zero_of_lt (by omega : c < μ + ij.2), zero_mul]

theorem retained_index {R μ ν θ A j : ℕ} (ij : ℕ × ℕ)
    (hij : ij ∈ antidiagonal ν)
    (h : j+A*ν < R-(θ+A*μ)) :
    θ+j + A*(μ+ij.2) < R := by
  have hh : ij.1 + ij.2 = ν := mem_antidiagonal.mp hij
  have he := Nat.mul_le_mul_left A (by omega : ij.2 ≤ ν)
  rw [Nat.mul_add]
  omega

/-- All higher terms already belong to the desired ideal power, in
any commutative ring, without restrictions on ramification. -/
theorem omitted_term {R : Type*} [CommRing R] (I : Ideal R)
    {p a : R} {A j ν s : ℕ}
    (hp : p ∈ I) (ha : a ∈ I^A) (hs : s ≤ j + A*ν) :
    p^j * a^ν ∈ I^s := by
  apply Ideal.pow_le_pow_right hs
  rw [pow_add, pow_mul]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hp _) (Ideal.pow_mem_pow ha _)
end PrimitiveProgressions

#print axioms PrimitiveProgressions.centers_card
#print axioms PrimitiveProgressions.centers_size
#print axioms PrimitiveProgressions.center_labels
#print axioms PrimitiveProgressions.doubleSum_card
#print axioms PrimitiveProgressions.target_count
#print axioms PrimitiveProgressions.progression_fraction
#print axioms PrimitiveProgressions.product_budget
#print axioms PrimitiveProgressions.totient_weight
#print axioms PrimitiveProgressions.sum_reorder
#print axioms PrimitiveProgressions.weighted_sum
#print axioms PrimitiveProgressions.euler_bound
#print axioms PrimitiveProgressions.count_exceptions
#print axioms PrimitiveProgressions.binomial_product
#print axioms PrimitiveProgressions.retained_index
#print axioms PrimitiveProgressions.omitted_term
