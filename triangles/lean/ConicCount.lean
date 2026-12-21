import ConicChord

/-!
# Summing the conic estimate

For a fixed triple of squarefree parts with product D ≤ H, use a
reference point to separate the sums into at most τ(D) classes.
For summation it suffices to weaken the chord bound
1 + floor(√(H/(2D))) to 2 floor(H/D).
-/

namespace TriangleCount

open Finset
open FreshFactor (sf)

variable {s : Finset Pair} {H D L k : ℕ}

theorem conic_fiber (hD : 0 < D) (hH : D ≤ H)
    (hs : ∀ u ∈ s, Valid H u ∧ triple sf u = D)
    {t : ℕ × ℕ × ℕ} (ht : ∀ u ∈ s, key sf u=t) :
    s.card ≤ D.divisors.card * (2*(H/D)) := by
  refine (conic_chord hD hs ht).trans (Nat.mul_le_mul_left _ ?_)
  have hr : 1 ≤ (H : ℝ) / D := by
    apply (one_le_div (by positivity)).mpr
    exact_mod_cast hH
  have hq : Real.sqrt ((H : ℝ) / (2 * D)) ≤ (H : ℝ) / D := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_comm (2:ℝ), ← div_div]
    constructor <;> nlinarith [sq_nonneg ((H : ℝ) / D - 1)]
  have hn := Nat.floor_mono hq
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hn
  have hd := Nat.div_pos hH hD
  omega


theorem conic_per_kernel (hD : 0 < D) (hH : D ≤ H)
    (hs : ∀ u ∈ s, Valid H u ∧ triple sf u = D) :
    s.card ≤ D.divisors.card ^ 4 * (2*(H/D)) := by
  let T := D.divisors
  calc
    _ ≤ (T ×ˢ (T ×ˢ T)).card * (T.card * (2*(H/D))) := by
      apply uniform_key (key sf)
      · intro u hu
        obtain ⟨a,b,c⟩ := triple_factors sf u
        rw [(hs u hu).2] at a b c
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨a,hD.ne'⟩,
          mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨b,hD.ne'⟩,Nat.mem_divisors.mpr ⟨c,hD.ne'⟩⟩⟩
      · exact fun _ _ _ hsub ht => conic_fiber hD hH (fun u hu => hs u (hsub hu)) ht
    _ = _ := by simp only [card_product,T]; ring

theorem conic_count (hk : 0 < k) (hH : H ≤ L^k)
    (hs : ∀ u ∈ s, Valid H u ∧ triple sf u ≤ H) :
    s.card ≤ (divisorConstant k * L)^4 * 2 * (H*(divisorConstant k * L)) := by
  let T := (divisorConstant k * L)^4
  calc
    _ ≤ ∑ D ∈ Icc 1 H, T * (2*(H/D)) := by
      apply byKey (triple sf)
      · intro u hu
        obtain ⟨h,hh⟩ := hs u hu
        exact mem_Icc.mpr ⟨triple_pos h (fun {i} _ => sf_pos i),hh⟩
      · intro D hd S hsub he
        have h₀ : 0 < D := (mem_Icc.mp hd).1
        have h₁ := (mem_Icc.mp hd).2
        apply (conic_per_kernel h₀ h₁ (fun u hu => ⟨(hs u (hsub hu)).1,he u hu⟩)).trans
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (tau_bound hk h₀ (h₁.trans hH)) 4)
    _ = T*2*∑ D ∈ Icc 1 H, H/D := by rw [← mul_sum,← mul_sum,← mul_assoc T]
    _ ≤ _ := Nat.mul_le_mul_left _ (divisor_sum hk hH)

end TriangleCount

#print axioms TriangleCount.conic_fiber
#print axioms TriangleCount.conic_per_kernel
#print axioms TriangleCount.conic_count
