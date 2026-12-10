import Mathlib.Tactic

/-!
# Finite residue sieve for the period-seven negative Pell equation

The remaining continued-fraction template has `F = 1+R*A`, digits
`B=A*F²`, `C=A*F`, and `2*t=A*F³+R`. The finite certificate chooses
one modulus for each of the 86 possible positive values of `R` and
the three exponent classes. Its verification checks every residue of `A`
modulo the chosen modulus. The final theorem applies to unrestricted
natural numbers `A` and `j`.
-/

namespace BenchmarkPellSevenSieve

/-- Denominator and twice the numerator of the residual template. -/
def residualPair (A R : ℕ) : ℕ × ℕ :=
  let F := 1+R*A
  let B := A*F^2
  let C := A*F
  let S := A*B+1
  let Y := C*S+A
  let p := Y^2+S^2
  (p, (A*F^3+R)*p+2*((B*C+1)*Y+B*S))

/-- The factor 26 accounts for the doubled numerator. -/
def target (j : ℕ) : ℕ := 26*29^(227+256*j)

/-- Each entry is verified by `finite_coverage`. Positions index `R-1`. -/
def witness (i : Fin 86) (j : Fin 3) : ℕ :=
  let block : Array ℕ := match j.val with
    | 0 => #[2, 3, 2, 67, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2,
      13, 2, 5, 2, 3, 2, 5, 2, 61, 2, 3, 2, 5, 2, 17,
      2, 3, 2, 7, 2, 13, 2, 3, 2, 97, 2, 5, 2, 3, 2,
      13, 2, 5, 2, 3, 2, 5, 2, 37, 2, 3, 2, 5, 2, 13,
      2, 3, 2, 17, 2, 61, 2, 3, 2, 13, 2, 5, 2, 3, 2,
      7, 2, 5, 2, 3, 2, 5, 2, 13, 2, 3]
    | 1 => #[2, 3, 2, 37, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2,
      13, 2, 5, 2, 3, 2, 5, 2, 37, 2, 3, 2, 5, 2, 17,
      2, 3, 2, 7, 2, 13, 2, 3, 2, 61, 2, 5, 2, 3, 2,
      13, 2, 5, 2, 3, 2, 5, 2, 67, 2, 3, 2, 5, 2, 13,
      2, 3, 2, 17, 2, 673, 2, 3, 2, 13, 2, 5, 2, 3, 2,
      7, 2, 5, 2, 3, 2, 5, 2, 13, 2, 3]
    | _ => #[2, 3, 2, 37, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2,
      13, 2, 5, 2, 3, 2, 5, 2, 37, 2, 3, 2, 5, 2, 17,
      2, 3, 2, 7, 2, 13, 2, 3, 2, 37, 2, 5, 2, 3, 2,
      13, 2, 5, 2, 3, 2, 5, 2, 37, 2, 3, 2, 5, 2, 13,
      2, 3, 2, 17, 2, 61, 2, 3, 2, 13, 2, 5, 2, 3, 2,
      7, 2, 5, 2, 3, 2, 5, 2, 13, 2, 3]
  block[i.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Each pair of residue indices has a modulus dividing the exponent
period. At all argument residues, either the denominator vanishes modulo
that modulus or the doubled numerator differs from the target modulo it. -/
theorem finite_coverage :
    ∀ (i : Fin 86) (j : Fin 3),
      let q := witness i j
      1 < q ∧ q ≤ 673 ∧ 29^768 ≡ 1 [MOD q] ∧
        ∀ a : Fin q,
          (residualPair a.val (i.val+1)).1 % q = 0 ∨
          (residualPair a.val (i.val+1)).2 % q ≠ target j.val % q := by
  decide +kernel

private theorem residual_modEq {q A B : ℕ} (R : ℕ) (h : A ≡ B [MOD q]) :
    (residualPair A R).1 ≡ (residualPair B R).1 [MOD q] ∧
    (residualPair A R).2 ≡ (residualPair B R).2 [MOD q] := by
  have hf := (Nat.ModEq.refl 1).add ((Nat.ModEq.refl R).mul h)
  have hb := h.mul (hf.pow 2)
  have hc := h.mul hf
  have hs := (h.mul hb).add (Nat.ModEq.refl 1)
  have hy := (hc.mul hs).add h
  have hp := (hy.pow 2).add (hs.pow 2)
  exact ⟨hp, (((h.mul (hf.pow 3)).add (Nat.ModEq.refl R)).mul hp).add
    ((Nat.ModEq.refl 2).mul ((((hb.mul hc).add (Nat.ModEq.refl 1)).mul hy).add (hb.mul hs)))⟩

private theorem target_modEq (j q : ℕ) (hq : 29^768 ≡ 1 [MOD q]) :
    target j ≡ target (j%3) [MOD q] := by
  apply (Nat.ModEq.refl 26).mul
  have he : 227+256*j = (227+256*(j%3))+768*(j/3) := by omega
  rw [he, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using
    (Nat.ModEq.refl (29^(227+256*(j%3)))).mul (hq.pow (j/3))

/-- No positive `R` in the required cube bound, at any argument `A`,
can produce both a prime denominator above 673 and the given benchmark
numerator at any `j ≥ 0`. -/
theorem residual_excluded (A R j : ℕ) (hR : 0 < R)
    (hK : R^3 ≤ 288*13^3) (hp : (residualPair A R).1.Prime)
    (hLarge : 673 < (residualPair A R).1) :
    (residualPair A R).2 ≠ target j := by
  have hb : R < 86 := by
    by_contra! h
    have hc := Nat.pow_le_pow_left h 3
    omega
  let i : Fin 86 := ⟨R-1, by omega⟩
  let j₀ : Fin 3 := ⟨j%3, Nat.mod_lt _ (by decide)⟩
  let q := witness i j₀
  obtain ⟨hq,hupper,hper,ha⟩ := finite_coverage i j₀
  have hidx : i.val+1=R := by dsimp [i]; omega
  rw [hidx] at ha
  have hqpos : 0 < q := by dsimp [q]; omega
  let a : Fin q := ⟨A%q, Nat.mod_lt _ hqpos⟩
  have hpair := residual_modEq R (Nat.mod_modEq A q)
  have ht := target_modEq j q hper
  intro heq
  rcases ha a with hzero | hmiss
  · have hdvd : q ∣ (residualPair A R).1 :=
      Nat.dvd_of_mod_eq_zero (calc
        (residualPair A R).1 % q = (residualPair (A%q) R).1 % q := hpair.1.symm
        _ = 0 := hzero)
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
    · change 1 < q at hq
      omega
    · change q ≤ 673 at hupper
      omega
  · apply hmiss
    change (residualPair (A%q) R).2 % q = target (j%3) % q
    calc
      (residualPair (A%q) R).2 % q = (residualPair A R).2 % q := hpair.2
      _ = target j % q := congrArg (fun n => n%q) heq
      _ = target (j%3) % q := ht

/-- Monotone polynomial giving the convergent numerator at digits
`A,B,C,C,B,A` and integer part `t`. -/
def traceBound (A B C t : ℕ) : ℕ :=
  let S := A*B+1
  let Y := C*S+A
  t*(Y^2+S^2)+(B*C+1)*Y+B*S

/-- Exact cutoff for the nonzero central quadratic with positive remainder. -/
theorem positive_remainder_size :
    let K := 288*13^3
    let W := 3*K
    let E := max (K*(1+2*W)+W) (2*K*W)
    let L₁ := 2*E^2*W+E*W+2*E*W^3+E*K+W*K
    let L₀ := E^2+2*E*W^2+E+W+W*K+W^4+K^2
    let A := 1+max L₀ L₁
    let B := A*E
    let d := B*W+E
    let t := (A*d+W)/2
    traceBound A B ((A+1)*W+2) t < 13*29^227 := by decide +kernel

/-- Exact cutoff for a zero remainder and unequal positive remainders `h,R`.
Here 796 is an integer upper bound for the square root of `K=632736`. -/
theorem unequal_remainder_size :
    let K := 288*13^3
    let E := K^2
    let A := E
    let B := A*E
    let d := E*(1+796*A)
    let t := (A*d+796)/2
    K < 796^2 ∧ traceBound A B (2*t) t < 13*29^227 := by decide +kernel

end BenchmarkPellSevenSieve

#print axioms BenchmarkPellSevenSieve.finite_coverage
#print axioms BenchmarkPellSevenSieve.residual_excluded
#print axioms BenchmarkPellSevenSieve.positive_remainder_size
#print axioms BenchmarkPellSevenSieve.unequal_remainder_size
