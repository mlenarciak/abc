import Mathlib.Tactic

/-!
Numerical transfers for the argument adjoining sparse unit sums to
an 11-adic approximant. The Subspace Theorem and the independence
argument for the functions are in the written proof.
-/

namespace EndpointSparseUnits
open Finset

/-- At each degree a complete block contributes zero. -/
theorem complete_block (d : ℕ) :
    ∑ j ∈ range (d+1), ((d : ℤ)-2*(j : ℤ)) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have h : ∑ j ∈ range (d+1), (((d+1 : ℕ) : ℤ)-2*(j : ℤ)) =
        ∑ j ∈ range (d+1), ((d : ℤ)-2*(j : ℤ)+1) := by
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [h, sum_add_distrib, ih]
    simp
    ring

/-- The dropped term has strictly positive total upper weight
after summing multiplicities at all conjugates. -/
theorem dropped_weight {m d total : ℝ} (hm : 3 ≤ m)
    (hd : 0 < d) (hs : total ≤ d) : 0 < d - 2*total/m := by
  have hp : 0 < m := by linarith
  rw [sub_pos, div_lt_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hm hd.le]

/-- At codimension proportional to the square of l/L, the linear
saving from a common divisor dominates the lost pivots. -/
theorem gcd_gain {M N L l C δ : ℝ} (hN : 0 < N) (hl : 0 < l)
    (hL : 0 < L) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsize : 2*M ≤ N) (hbox : M*L^2 ≤ N*l^2*C)
    (hcut : 2*C^2*l < δ*L) :
    C*M*L - (N-M)*l*δ < 0 := by
  have h1 := mul_le_mul_of_nonneg_left hbox hC
  have h2 := mul_lt_mul_of_pos_left hcut (show 0 < N*l by positivity)
  have h3 := mul_le_mul_of_nonneg_right hsize (show 0 ≤ l*δ*L by positivity)
  apply lt_of_mul_lt_mul_right _ hL.le
  linarith only [h1,h2,h3]

/-- A common prime satisfying the benchmark size condition already
puts the benchmark index in the logarithmic height range. -/
theorem shared_cutoff (a b H p x : ℕ) (ha : a ≤ H) (hb : b ≤ H)
    (hpos : 0 < a^4+b^4) (hd : p ∣ a^4+b^4) (hx : x^3 ≤ p^4) :
    x^3 ≤ 16*H^16 := by
  have hp := Nat.le_of_dvd hpos hd
  calc
    x^3 ≤ p^4 := hx
    _ ≤ (H^4+H^4)^4 := Nat.pow_le_pow_left (le_trans hp
      (Nat.add_le_add (Nat.pow_le_pow_left ha 4) (Nat.pow_le_pow_left hb 4))) 4
    _ = _ := by ring

end EndpointSparseUnits

#print axioms EndpointSparseUnits.complete_block
#print axioms EndpointSparseUnits.dropped_weight
#print axioms EndpointSparseUnits.gcd_gain
#print axioms EndpointSparseUnits.shared_cutoff
