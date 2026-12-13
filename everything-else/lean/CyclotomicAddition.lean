import Mathlib.Tactic

namespace CyclotomicAddition
variable {R : Type*} [CommRing R]

def F (u v : R) := u^6+u^3*v^3+v^6
def U (u v : R) := u^6*(u^3+v^3)^2*(u^6+2*u^3*v^3+3*v^6)*(u^6+2*v^6)
def V (u v : R) := v^18*(2*u^3+v^3)^2

theorem addition (u v : R) : U u v+V u v=(F u v)^4 := by unfold U V F; ring
theorem difference (u v : R) : 4*F u v-(2*u^3+v^3)^2=3*v^6 := by unfold F; ring

theorem exact_order {K : Type*} [Field K] (t : K) (h2 : (2:K)≠0)
    (h3 : (3:K)≠0) (h : t^12-t^6+1=0) : orderOf t=36 := by
  have he : t^18 = -1 := by linear_combination (t^6+1)*h
  have hf : t^36=1 := by rw [show t^36=(t^18)^2 by ring, he];ring
  have hd := orderOf_dvd_of_pow_eq_one hf
  have h18 : ¬orderOf t ∣ 18 := by
    intro hn
    have hh := orderOf_dvd_iff_pow_eq_one.mp hn
    exact h2 (by linear_combination he-hh)
  have h12 : ¬orderOf t ∣ 12 := by
    intro hn
    have hh := orderOf_dvd_iff_pow_eq_one.mp hn
    have h6 : t^6 = 2 := by linear_combination hh-h
    exact h3 (by linear_combination hh-(t^6+2)*h6)
  have bound := Nat.le_of_dvd (by decide : 0<36) hd
  have small : ∀ n : Fin 37, n.val ∣ 36 → ¬n.val ∣ 12 → ¬n.val ∣ 18 → n.val=36 := by decide
  exact small ⟨orderOf t,Nat.lt_succ_of_le bound⟩ hd h12 h18

end CyclotomicAddition
#print axioms CyclotomicAddition.addition
#print axioms CyclotomicAddition.difference
#print axioms CyclotomicAddition.exact_order
