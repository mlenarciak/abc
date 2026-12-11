import OneDenominator
import TwoNormsBenchmark

/-!
A fixed power saving on the bounded denominator support suffices
for finiteness on the exponential benchmark.
-/

namespace OneDenominator

open TwoNorms TwoNorms.Benchmark UniqueFactorizationMonoid

def SmallSupport (α : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ A t G D k : ℕ, Chart A t G D k →
    radical t ≤ 377 → (A:ℝ) ≤ K * D * (A:ℝ)^α

theorem small_of_criterion (h : Criterion) {α : ℝ} (ha : 0 < α) : SmallSupport α := by
  obtain ⟨K,hK,ht⟩ := h α ha
  refine ⟨K*377^2,by positivity,?_⟩
  intro A t G D k hh hr
  have hr' : ((radical t:ℕ):ℝ) ≤ 377 := by exact_mod_cast hr
  calc
    _ ≤ K*D*((radical t:ℕ):ℝ)^2*(A:ℝ)^α := ht _ _ _ _ _ hh
    _ ≤ K*D*377^2*(A:ℝ)^α := by gcongr
    _ = _ := by ring

theorem benchmark_restriction {α : ℝ} (ha : 0 ≤ α) (h : SmallSupport α) : Restricted α := by
  obtain ⟨K,hK,ht⟩ := h
  let L := K*(2:ℝ)^α
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L+1,by positivity,?_⟩
  rintro b z ⟨⟨m,hm⟩,_⟩
  let u := 13*29^b
  let D := m*(u^2+2*1^2)
  have hu : 0 < u := by dsimp [u]; positivity
  have ho : u%2 = 1 := by
    unfold u
    rw [Nat.mul_mod,Nat.pow_mod,show 29%2=1 by decide,one_pow]
    decide
  have hf : sumSq u 1 = F b := norm_eq b
  have hu' : pair u 1 = D*z^2 := by unfold pair; rw [hf,hm]; dsimp [D]; ring
  have hD : 0 < (D:ℝ) := by
    have hm' : m ≠ 0 := by
      intro he
      have hh : 0 < F b := by unfold F; positivity
      simp [hm,he] at hh
    dsimp [D]
    positivity
  have hc := chart_of_factor hu (by decide : 0 < 1) (Nat.coprime_one_right _) ho hu'
  have hb := ht _ _ _ _ _ hc (radical_le b)
  have hx : pair u 1 ≤ 2*(F b)^2 := by
    unfold pair
    rw [← hf]
    unfold sumSq
    nlinarith
  have hpow : (pair u 1:ℝ)^α ≤ (2:ℝ)^α*((F b:ℝ)^α)^2 := by
    calc
      _ ≤ ((2:ℝ)*(F b:ℝ)^2)^α := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx) ha
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast (F b:ℝ) 2,
          ← Real.rpow_mul (by positivity),← Real.rpow_natCast ((F b:ℝ)^α) 2,
          ← Real.rpow_mul (by positivity),mul_comm ((2:ℕ):ℝ) α]
  have hK' : L ≤ (L+1)^2 := by nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hD
  calc
    (D:ℝ)*(z:ℝ)^2 = (pair u 1:ℝ) := by rw [hu']; push_cast; rfl
    _ ≤ K*D*(pair u 1:ℝ)^α := hb
    _ ≤ K*D*((2:ℝ)^α*((F b:ℝ)^α)^2) := by gcongr
    _ = (D:ℝ)*L*((F b:ℝ)^α)^2 := by dsimp [L]; ring
    _ ≤ (D:ℝ)*(L+1)^2*((F b:ℝ)^α)^2 := by gcongr
    _ = _ := by ring

theorem benchmark_of_small_support {α : ℝ} (ha : 0 ≤ α) (hs : α < 3/8)
    (test : SmallSupport α) : {b : ℕ | ∃ d, Hits b d}.Finite :=
  strict_cutoff ha hs (benchmark_restriction ha test)

#print axioms small_of_criterion
#print axioms benchmark_restriction
#print axioms benchmark_of_small_support

end OneDenominator
