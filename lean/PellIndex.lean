import Mathlib.Tactic

namespace PellIndex

/-- The quotient of the real coordinate of an odd Pell power by its initial
real coordinate, represented by its second-order recurrence. -/
def Q (v : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 4*v^2+3
  | k+2 => (4*v^2+2)*Q v (k+1)-Q v k

theorem congruence (v : ℤ) (k : ℕ) :
    (4*v^2) ∣ Q v k - (2*(k:ℤ)+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => refine ⟨1, ?_⟩; simp [Q]
  | more k ih jh =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := jh
    refine ⟨Q v (k+1) + 2*b - a, ?_⟩
    rw [Q]
    push_cast at *
    linear_combination 2*hb-ha

theorem growth {v : ℤ} (hv : 1 ≤ v) (k : ℕ) :
    1 ≤ Q v k ∧ Q v k + 2 < Q v (k+1) := by
  induction k with
  | zero => simp [Q]; nlinarith [sq_nonneg (v-1)]
  | succ k ih =>
    change 1 ≤ Q v (k+1) ∧ Q v (k+1)+2 < (4*v^2+2)*Q v (k+1)-Q v k
    have h : 0 ≤ 4*v^2*Q v (k+1) := by
      have hp : 0 ≤ Q v (k+1) := by omega
      positivity
    constructor <;> nlinarith [ih.1, ih.2]

theorem strict_lower {v : ℤ} (hv : 1 ≤ v) (k : ℕ) :
    2*((k+1:ℕ):ℤ)+1 < Q v (k+1) := by
  induction k with
  | zero => simp [Q]; positivity
  | succ k ih =>
    have h := (growth hv (k+1)).2
    push_cast at *
    linarith

theorem supported_index_mod_four {v : ℤ} {k a b : ℕ}
    (h : Q v k = 13^a * 29^b) : (2*(k:ℤ)+1) % 4 = 1 := by
  obtain ⟨c,hc⟩ := congruence v k
  have he : Q v k = (2*(k:ℤ)+1)+4*(v^2*c) := by linear_combination hc
  have hs : (Q v k)%4 = 1 := by
    have h13 : (13:ℤ) ≡ 1 [ZMOD 4] := by decide
    have h29 : (29:ℤ) ≡ 1 [ZMOD 4] := by decide
    rw [h]
    simpa using ((h13.pow a).mul (h29.pow b)).eq
  rw [he] at hs
  omega

/-- Applied to minus the ratio of the two reduced conjugates. -/
theorem prime_order_dvd {G : Type*} [Group G] [Fintype G]
    {t : ℕ} (ht : t.Prime) (s : G) (hne : s ≠ 1) (hs : s^t = 1) :
    t ∣ Fintype.card G := by
  have ho : orderOf s = t :=
    (ht.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hs)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  rw [← ho]
  exact orderOf_dvd_card

/-- Once a prime other than the index yields the order divisibility, neither
candidate support prime can occur. -/
theorem finite_obstruction {t q : ℕ} (ht : t.Prime) (hm : t % 4 = 1)
    (hq : q = 13 ∨ q = 29) (hd : t ∣ q-1) : False := by
  have h : t ∣ 12 ∨ t ∣ 28 := by
    rcases hq with rfl | rfl
    · exact Or.inl hd
    · exact Or.inr hd
  have small : t < 29 := by
    rcases h with h | h <;> have hle := Nat.le_of_dvd (by decide) h <;> omega
  have tested : ∀ s : Fin 29, s.val.Prime → s.val % 4 = 1 →
      ¬ (s.val ∣ 12 ∨ s.val ∣ 28) := by decide
  exact tested ⟨t, small⟩ ht hm h

/-- In Q(√2), the third and fifth powers yield prime real coordinates
outside the criterion, witnessing each restriction on the support. -/
theorem support_examples :
    Q 1 1 = 7 ∧ Q 1 2 = 41 ∧ (7:ℤ)^2+1 = 2*5^2 ∧
      (41:ℤ)^2+1 = 2*29^2 := by decide

end PellIndex

#print axioms PellIndex.congruence
#print axioms PellIndex.strict_lower
#print axioms PellIndex.supported_index_mod_four
#print axioms PellIndex.prime_order_dvd
#print axioms PellIndex.finite_obstruction
#print axioms PellIndex.support_examples
