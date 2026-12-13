import Mathlib.Data.Nat.ModEq

/-! Two local nonsquare tests on the indexed benchmark. The finite counts
use decidable computation with the Lean kernel. -/

namespace BenchmarkRedeiPeriod

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def benchmark (j : ℕ) : ℕ := 1 + 169 * 29^(454 + 512*j)

/-- For the least residue v modulo p², test whether v/p is a nonzero
nonsquare modulo p and v is divisible by p. -/
def passes (p v : ℕ) : Bool :=
  v % p == 0 && v / p != 0 &&
    (List.range p).all (fun u => u*u % p != v / p)

def joint (j : ℕ) : Bool :=
  passes 5 (benchmark j % 25) && passes 61 (benchmark j % 3721)

private theorem reduce_benchmark (m a r t j : ℕ)
    (ha : 169 * 29^454 ≡ a [MOD m]) (hr : 29^512 ≡ r [MOD m])
    (ht : r^t ≡ 1 [MOD m]) :
    benchmark j % m = (1 + a * r^(j % t)) % m := by
  have hexp : r^(j % t) ≡ r^j [MOD m] := calc
    r^(j % t) ≡ r^(j % t) * 1^(j / t) [MOD m] := by rw [one_pow, Nat.mul_one]
    _ ≡ r^(j % t) * (r^t)^(j / t) [MOD m] := (ht.symm.pow _).mul_left _
    _ = r^j := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  change benchmark j ≡ 1 + a * r^(j % t) [MOD m]
  rw [benchmark, pow_add, pow_mul, ← Nat.mul_assoc]
  exact (ha.mul ((hr.pow j).trans hexp.symm)).add_left 1

theorem residue_five (j : ℕ) :
    benchmark j % 25 = (1 + 14 * 16^(j % 5)) % 25 :=
  reduce_benchmark _ _ _ _ j (by decide) (by decide) (by decide)

theorem residue_sixty_one (j : ℕ) :
    benchmark j % 3721 = (1 + 48 * 1416^(j % 183)) % 3721 :=
  reduce_benchmark _ _ _ _ j (by decide) (by decide) (by decide)

/-- The two reduced multipliers have exact orders 5 and 183. -/
theorem multiplier_orders :
    16^5 % 25 = 1 ∧ 1416^183 % 3721 = 1 ∧
    (List.range 4).all (fun j => 16^(j+1) % 25 != 1) = true ∧
    (List.range 182).all (fun j => 1416^(j+1) % 3721 != 1) = true := by decide

/-- Explicit square roots for both off-diagonal residue symbols. -/
theorem off_diagonal_squares :
    1^2 ≡ 61 [MOD 5] ∧ 26^2 ≡ 5 [MOD 61] := by decide

private def five (j : ℕ) := passes 5 ((1 + 14 * 16^(j % 5)) % 25)
private def sixtyOne (j : ℕ) := passes 61 ((1 + 48 * 1416^(j % 183)) % 3721)

private theorem joint_eq (j : ℕ) : joint j = (five j && sixtyOne j) := by
  simp only [joint, five, sixtyOne, residue_five, residue_sixty_one]

theorem periodic (j : ℕ) : joint (j+915) = joint j := by
  simp [joint_eq, five, sixtyOne, Nat.add_mod]

theorem local_counts :
    ((List.range 5).filter five).length = 2 ∧
    ((List.range 183).filter sixtyOne).length = 30 := by decide

theorem joint_count : ((List.range 915).filter joint).length = 60 := by
  rw [show joint = fun j => five j && sixtyOne j from funext joint_eq]
  decide

end BenchmarkRedeiPeriod

#print axioms BenchmarkRedeiPeriod.periodic
#print axioms BenchmarkRedeiPeriod.joint_count
