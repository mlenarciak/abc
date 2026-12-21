import SharpTriangle

/-!
The product of the six quotients L/rad(L) gives the radical ratio exactly.
All identities are over the naturals, with denominators cleared.
-/

namespace SharpTriangle

open UniqueFactorizationMonoid
open Carrier (L full)

variable {m n : ℕ}

noncomputable def excess (m n : ℕ) : ℕ :=
  ∏ i : Fin 6, L m n i / radical (L m n i)

theorem product_excess (m n : ℕ) : P m n * excess m n = full m n := by
  unfold P excess full
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => Nat.mul_div_cancel' radical_dvd_self

theorem excess_eq (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    2 * radical (M m n) * excess m n = d m n * M m n := by
  have hd : 0 < d m n := by rw [divisor hc]; split <;> decide
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
  calc
    _ = 2 * d m n ^ 2 * radical (M m n) * excess m n := by ring
    _ = full m n := by rw [← exact_product hm hn hc,product_excess]
    _ = _ := by rw [product]; ring

/-- W²/rad(xyW) = 2EW/(dxy). -/
theorem ratio_eq (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    W m n ^ 2 * (d m n * x m n * y m n) =
      2 * excess m n * W m n * radical (M m n) := by
  calc
    _ = d m n * M m n * W m n := by unfold M; ring
    _ = _ := by rw [← excess_eq hm hn hc]; ring

theorem second_equality_iff (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (ha : Allowed m n) :
    10 * W m n ^ 2 = 21 * radical (M m n) ↔ m = 1 ∧ n = 2 := by
  constructor
  · intro he
    by_cases hw : 2 ≤ min m n
    · have h := interior hm hn hc ha hw
      linarith only [he,h,Nat.radical_pos (M m n)]
    by_cases h : m = 1 ∧ n = 1
    · obtain ⟨rfl,rfl⟩ := h
      linarith only [he,attained.2.2.2,Nat.radical_pos (M 1 1)]
    by_contra hb
    have hu : 10 * U m n < 21 * V m n := by
      unfold U V
      rcases (show (m = 1 ∧ 3 ≤ n) ∨ (n = 1 ∧ 2 ≤ m) by omega) with ⟨rfl,h₁⟩|⟨rfl,h₁⟩
      · nlinarith
      · nlinarith
    have hu' : 0 < U m n := by unfold U; positivity
    have hr := reduced hm hn hc ha (Or.inl rfl)
    rw [show min m n = 1 by omega,one_mul,one_mul] at hr
    have H : 10 * U m n ^ 2 = 21 * (d m n ^ 2 * radical (M m n)) := by
      rw [show U m n = W m n * d m n from (height m n).symm,mul_pow,← mul_assoc,he]
      ring
    linarith only [H,hr,Nat.mul_lt_mul_of_pos_right hu hu']
  · rintro ⟨rfl,rfl⟩
    exact next_attained.2.2.2

end SharpTriangle

#print axioms SharpTriangle.ratio_eq
#print axioms SharpTriangle.second_equality_iff
