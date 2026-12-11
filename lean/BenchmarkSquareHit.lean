import Mathlib.Tactic

namespace BenchmarkSquareHit

/-- Two hits in a divisibility chain force the square to divide a signed
neighbor of the quotient. The proof cancels by subtracting the two hits. -/
theorem square_neighbor {p x k : ℕ} (hp : p.Prime) (ho : 2 < p) (hk : 1 < k)
    (first : p^2 ∣ 1+169*x^2) (second : p^2 ∣ 1+169*(x*k)^2) :
    p^2 ∣ k-1 ∨ p^2 ∣ k+1 := by
  have hsub := Nat.dvd_sub (dvd_mul_of_dvd_left first (k^2)) second
  have e : (1+169*x^2)*k^2 - (1+169*(x*k)^2) = (k-1)*(k+1) := by
    obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
    rw [Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e] at hsub
  by_cases h : p ∣ k-1
  · have hn : ¬ p ∣ k+1 := by
      intro h'
      have htwo := Nat.dvd_sub h' h
      rw [show k+1-(k-1)=2 by omega] at htwo
      have := Nat.le_of_dvd (by decide : 0<2) htwo
      omega
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right hsub)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hsub)

/-- The gap itself excludes an exceptional second hit, even without using
the lower size bound supplied by the first value. -/
theorem gap {p x k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 0 < x) (hk : 1 < k)
    (first : p^2 ∣ 1+169*x^2) (second : p^2 ∣ 1+169*(x*k)^2) :
    p^2 ≤ k+1 ∧ p^4 < (x*k)^3 := by
  have h : p^2 ≤ k+1 := by
    rcases square_neighbor hp (by omega) hk first second with h | h
    · have := Nat.le_of_dvd (by omega : 0 < k-1) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  have hp2 : 2*p ≤ k := by nlinarith [Nat.mul_self_le_mul_self hp5]
  have hlin : p^2 ≤ 2*k := by omega
  have hsq := Nat.pow_le_pow_left hlin 2
  have hbig : 4*k^2 < k^3 := by
    have := Nat.mul_lt_mul_of_pos_right (by omega : 4 < k) (by positivity : 0 < k^2)
    nlinarith only [this]
  have hprod : k ≤ x*k := by nlinarith only [Nat.mul_le_mul_right k hx]
  exact ⟨h,lt_of_lt_of_le (by nlinarith only [hsq,hbig] : p^4 < k^3)
    (Nat.pow_le_pow_left hprod 3)⟩

private theorem binomial_first_order (n : ℕ) (a p : ℤ) :
    ∃ z : ℤ, (1+a*p^2)^n = 1+(n : ℤ)*a*p^2+z*p^4 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z+(n : ℤ)*a^2+z*a*p^2, ?_⟩
    rw [pow_succ, hz, Nat.cast_succ]
    ring

/-- The first two nonconstant terms of the Fermat power at a square hit.
The fourth-modulus congruence uses only the displayed integer identities. -/
theorem square_hit_mod_fourth (h : ℕ) (p s u : ℤ)
    (hp : p = 4*(h : ℤ)+1) (hhit : u^2+1 = 2*s*p^2) :
    Int.ModEq (p^4) (u^(4*h)) (1+s*p^2-s*p^3) := by
  have hneg : u^2 = -(1+(-2*s)*p^2) := by linear_combination hhit
  have hfour : u^4 = (1+(-2*s)*p^2)^2 := by
    calc
      u^4 = (u^2)^2 := by ring
      _ = (1+(-2*s)*p^2)^2 := by rw [hneg]; ring
  have heven : u^(4*h) = (1+(-2*s)*p^2)^(2*h) := by
    rw [pow_mul, hfour, ← pow_mul]
  obtain ⟨z, hz⟩ := binomial_first_order (2*h) (-2*s) p
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-z, ?_⟩
  rw [heven, hz, hp]
  push_cast
  ring

end BenchmarkSquareHit

#print axioms BenchmarkSquareHit.square_neighbor
#print axioms BenchmarkSquareHit.gap

#print axioms BenchmarkSquareHit.square_hit_mod_fourth
