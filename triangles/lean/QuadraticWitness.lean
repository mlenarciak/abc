import Mathlib

namespace QuadraticWitness
def A (x y : ℕ) := x^2+y^2
def B (x y : ℕ) := 2*x^2+y^2
def C (x y : ℕ) := x^2+2*y^2

theorem reductions {q x y : ℕ} (hy : q∣y) :
    (A x y : ZMod q)=(x:ZMod q)^2 ∧
    (B x y : ZMod q)=2*(x:ZMod q)^2 ∧
    (C x y : ZMod q)=(x:ZMod q)^2 := by
  have h := (ZMod.natCast_eq_zero_iff ..).2 hy
  simp [A,B,C,h]

theorem characters {q x y : ℕ} [Fact q.Prime] (hq : q≠2) (hy : q∣y) (hx : ¬q∣x) :
    legendreSym q (A x y)=1 ∧ legendreSym q (2*(B x y):ℕ)=1 ∧
    legendreSym q (C x y)=1 ∧ (2∣B x y → legendreSym q (B x y/2)=1) := by
  obtain ⟨ha,hb,hc⟩ := reductions hy (x:=x)
  have nx : (x:ZMod q)≠0 := fun h => hx ((ZMod.natCast_eq_zero_iff ..).1 h)
  have two : (2:ZMod q)≠0 := by
    intro e
    exact hq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff ..).1 e))
  have witness (n : ℕ) (z : ZMod q) (hz : z≠0) (e : (n:ZMod q)=z^2) :
      legendreSym q n=1 :=
    (legendreSym.eq_one_iff' q (e ▸ pow_ne_zero 2 hz)).2 ⟨z,e.trans (pow_two _)⟩
  refine ⟨witness _ _ nx ha,witness _ (2*(x:ZMod q)) (mul_ne_zero two nx) ?_,
    witness _ _ nx hc,?_⟩
  · push_cast;rw [hb];ring
  · intro he
    apply witness _ _ nx
    have h := congrArg (fun n : ℕ => (n:ZMod q)) (Nat.mul_div_cancel' he)
    push_cast at h
    exact mul_left_cancel₀ two (h.trans hb)

end QuadraticWitness
#print axioms QuadraticWitness.reductions
#print axioms QuadraticWitness.characters
