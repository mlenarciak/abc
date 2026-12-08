import Mathlib
namespace SeedDenominator
theorem no_odd_pole {K : Type*} [Field K] (r s d h : K)
    (two : (2:K)≠0) (primitive : r≠0 ∨ s≠0)
    (eq : r^4+s^4=2*d*h^2) (pole : r*s*(r^2-s^2)=0) :
    2*d*h*(r^2+s^2)≠0 := by
  have good : r^4+s^4≠0 ∧ r^2+s^2≠0 := by
    rcases mul_eq_zero.mp pole with a|a
    · rcases mul_eq_zero.mp a with hr|hs
      · have : s≠0 := primitive.resolve_left (by simpa using hr)
        simp [hr,this]
      · have : r≠0 := primitive.resolve_right (by simpa using hs)
        simp [hs,this]
    · have a' := sub_eq_zero.mp a
      have hs : s≠0 := by
        intro e
        have hr : r=0 := by simpa [e] using a'
        simp [hr,e] at primitive
      have e : r^4+s^4=2*s^4 := by linear_combination (r^2+s^2)*a'
      rw [e,a',←two_mul]
      exact ⟨mul_ne_zero two (pow_ne_zero _ hs),mul_ne_zero two (pow_ne_zero _ hs)⟩
  have hd : d≠0 := by intro e; exact good.1 (by simpa [e] using eq)
  have hh : h≠0 := by intro e; exact good.1 (by simpa [e] using eq)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two hd) hh) good.2

theorem dyadic : ∀ r s d h : ZMod 8, (∃ i, r=2*i+1) → (∃ i, s=2*i+1) →
    r^4+s^4=2*d*h^2 → r*s*(r^2-s^2)=0 ∧ 2*d*h*(r^2+s^2)=4 := by
  decide +kernel
end SeedDenominator
#print axioms SeedDenominator.no_odd_pole
#print axioms SeedDenominator.dyadic
