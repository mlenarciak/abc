import Mathlib.Tactic

namespace PrimitiveMonodromy

/-- Arithmetic transfer for the primitive monodromy vector. The first
hypothesis on norms is the Ribet input; scaling gives the second. The last
identity is the Pastén input. The geometric identities are hypotheses. -/
theorem primitive_norms {c i g δ₁ j c₁₃ h rawNorm primitiveNorm : ℕ}
    (hc : 0 < c) (index : c = g * i)
    (ribet : rawNorm = c * δ₁)
    (scaled : rawNorm = g^2 * primitiveNorm)
    (pasten : δ₁ * j^2 * i^2 = c * c₁₃ * h) :
    i^2 * δ₁ = c * primitiveNorm ∧ j^2 * primitiveNorm = c₁₃ * h := by
  have first : i^2 * δ₁ = c * primitiveNorm := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      c * (i^2 * δ₁) = i^2 * rawNorm := by rw [ribet]; ring
      _ = c * (c * primitiveNorm) := by rw [scaled, index]; ring
  refine ⟨first, Nat.eq_of_mul_eq_mul_left hc ?_⟩
  calc
    c * (j^2 * primitiveNorm) = j^2 * (c * primitiveNorm) := by ring
    _ = δ₁ * j^2 * i^2 := by rw [← first]; ring
    _ = c * (c₁₃ * h) := by rw [pasten]; ring

/-- With total weight W, an upper bound B on every absolute coordinate
bounds the positive diagonal monodromy norm by W B². -/
theorem weighted_norm_le {ι : Type*} (s : Finset ι) (w : ι → ℕ) (v : ι → ℤ)
    (B : ℕ) (bound : ∀ a ∈ s, (v a).natAbs ≤ B) :
    (∑ a ∈ s, w a * (v a).natAbs^2) ≤ (∑ a ∈ s, w a) * B^2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun a ha => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound a ha) _))

/-- On a primitive line the projection coefficient is k * J(x) / n.
If the pairing values generate and attain iℤ, and n = i*m, its integral
clearing scalars are exactly the multiples of m. -/
theorem projector_clearers {X : Type*} (J : X → ℤ) {n i m : ℤ}
    (hi : i ≠ 0) (norm : n = i*m) (values : ∀ x, i ∣ J x)
    (attains : ∃ x, J x = i) (k : ℤ) :
    (∀ x, n ∣ k * J x) ↔ m ∣ k := by
  subst n
  constructor
  · intro clear
    obtain ⟨x, hx⟩ := attains
    obtain ⟨z, hz⟩ := clear x
    rw [hx] at hz
    refine ⟨z, mul_left_cancel₀ hi ?_⟩
    linear_combination hz
  · rintro ⟨z, rfl⟩ x
    obtain ⟨t, ht⟩ := values x
    exact ⟨z*t, by rw [ht]; ring⟩

end PrimitiveMonodromy

#print axioms PrimitiveMonodromy.primitive_norms
#print axioms PrimitiveMonodromy.weighted_norm_le

#print axioms PrimitiveMonodromy.projector_clearers
