import Mathlib.Tactic

namespace IsogenySieve
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

def degrees : List ℕ := [2,3,5,7,11,13,17,19,37,43,67,163]
def auxiliary : List ℕ := [7,17,37,61,67,97,193,257]

def squareParameter (j : ℕ) := 169 * 29^(2*(227+256*j))

theorem three_steps (q j : ℕ) (h : 29^1536 ≡ 1 [MOD q]) :
    squareParameter (j+3) ≡ squareParameter j [MOD q] := by
  unfold squareParameter
  rw [show 2*(227+256*(j+3)) = 2*(227+256*j)+1536 by omega, pow_add, ← mul_assoc]
  simpa only [mul_one] using (Nat.ModEq.refl (169*29^(2*(227+256*j)))).mul h

theorem period (q r n : ℕ) (h : 29^1536 ≡ 1 [MOD q]) :
    squareParameter (r+3*n) ≡ squareParameter r [MOD q] := by
  induction n with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using Nat.ModEq.refl (squareParameter r)
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (three_steps q _ h).trans ih

def roots (q z : ℕ) := if z%q=0 then 1 else if z^((q-1)/2)%q=1 then 2 else 0
def trace (q z : ℕ) : ℤ :=
  let a := (q-(3*z*(z+1))%q)%q
  let b := (q-(2*z*(z+1)^2)%q)%q
  let count := 1 + ((List.range q).map (fun x => roots q (x^3+a*x+b))).sum
  (q:ℤ)+1-count

def test (q l z : ℕ) : Bool :=
  let a := trace q z
  decide (q ≠ l ∧ z ≠ 0 ∧ (z+1)%q ≠ 0) &&
    (List.range l).all (fun n => decide (((n:ℤ)^2-a*n+q) % l ≠ 0))

theorem auxiliaries (q : ℕ) (hq : q ∈ auxiliary) :
    Nat.Prime q ∧ 29^1536 ≡ 1 [MOD q] := by
  simp [auxiliary] at hq
  rcases hq with h|h|h|h|h|h|h|h <;> subst q <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem finite_test :
    ([0,1,2] : List ℕ).all (fun r => degrees.all (fun l =>
      auxiliary.any (fun q => test q l (squareParameter r % q)))) = true := by decide

theorem all_indices (j l : ℕ) (hl : l ∈ degrees) :
    ∃ q ∈ auxiliary, Nat.Prime q ∧ test q l (squareParameter j % q) = true := by
  have hr : j%3 ∈ ([0,1,2] : List ℕ) := by
    simp
    omega
  have ht := List.all_eq_true.mp (List.all_eq_true.mp finite_test (j%3) hr) l hl
  obtain ⟨q,hq,hw⟩ := List.any_eq_true.mp ht
  obtain ⟨hp,hh⟩ := auxiliaries q hq
  have h := period q (j%3) (j/3) hh
  rw [Nat.mod_add_div] at h
  exact ⟨q,hq,hp,by simpa only [show squareParameter j % q = squareParameter (j%3) % q from h] using hw⟩

end IsogenySieve

#print axioms IsogenySieve.all_indices
