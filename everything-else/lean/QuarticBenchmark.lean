import Mathlib.Tactic
import BenchmarkDescent

namespace QuarticBenchmark

/-- The square controlling all the good-prime tests along b = 227 + 256 j. -/
def controlSquare (j : ℕ) : ℕ := 169 * 29 ^ (2 * (227 + 256 * j))

theorem control_period {p : ℕ} (period : 29 ^ 1536 ≡ 1 [MOD p]) (j : ℕ) :
    controlSquare (j + 3) ≡ controlSquare j [MOD p] := by
  have e : 2 * (227 + 256 * (j + 3)) = 2 * (227 + 256 * j) + 1536 := by omega
  unfold controlSquare
  rw [e, pow_add, ← mul_assoc]
  simpa only [mul_one] using (Nat.ModEq.refl (169 * 29 ^ (2 * (227 + 256 * j)))).mul period

theorem controls_repeat {p : ℕ} (period : 29 ^ 1536 ≡ 1 [MOD p]) (r n : ℕ) :
    controlSquare (r + 3 * n) ≡ controlSquare r [MOD p] := by
  induction n with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using Nat.ModEq.refl (controlSquare r)
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (control_period period (r + 3 * n)).trans ih

theorem test_primes : Nat.Prime 37 ∧ Nat.Prime 61 ∧ Nat.Prime 67 ∧ Nat.Prime 577 := by
  norm_num

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
theorem periods : 29 ^ 1536 ≡ 1 [MOD 37] ∧ 29 ^ 1536 ≡ 1 [MOD 61] ∧
    29 ^ 1536 ≡ 1 [MOD 67] ∧ 29 ^ 1536 ≡ 1 [MOD 577] := by decide

/-- Number of roots of y²=z given its quadratic character at an odd prime. -/
private def rootNumber (p z : ℕ) : ℕ :=
  if z % p = 0 then 1 else if (z % p) ^ ((p - 1) / 2) % p = 1 then 2 else 0

/-- Quadratic-character check and point count including the point at infinity. -/
def controlRow (p r : ℕ) : ℕ × ℕ :=
  let z := controlSquare r % p
  let f := (z + 1) % p
  let d := f * ((p + 1) / 2) % p
  let a := (p - (3 * z * f) % p) % p
  let b := (p - (2 * z * f * f) % p) % p
  let points := 1 + ((List.range p).map (fun x => rootNumber p (x^3 + a*x + b))).sum
  (d ^ ((p - 1) / 2) % p, points)

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
theorem character_and_points :
    controlRow 37 0 = (36, 33) ∧ controlRow 61 0 = (60, 55) ∧
    controlRow 61 1 = (60, 57) ∧ controlRow 67 1 = (66, 55) ∧
    controlRow 67 2 = (66, 71) ∧ controlRow 577 2 = (576, 544) := by decide

/-- Two coprime imaginary Fourier coefficients force an integral coordinate. -/
theorem coordinate_integral (z : ℂ) (m n u v : ℤ) (bezout : u*m + v*n = 1)
    (hm : ∃ a : ℤ, (m : ℂ)*z = a) (hn : ∃ b : ℤ, (n : ℂ)*z = b) :
    ∃ c : ℤ, z = c := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  have hz : (u : ℂ)*m + (v : ℂ)*n = 1 := by exact_mod_cast bezout
  refine ⟨u*a + v*b, ?_⟩
  calc
    z = ((u : ℂ)*m + (v : ℂ)*n)*z := by rw [hz, one_mul]
    _ = (u : ℂ)*((m : ℂ)*z) + (v : ℂ)*((n : ℂ)*z) := by ring
    _ = _ := by rw [ha, hb]; push_cast; ring

theorem three_certificates :
    (3 : ℤ)*5 - 2*7 = 1 ∧ (8 : ℤ)*5 - 3*13 = 1 ∧ (-11 : ℤ)*3 + 34 = 1 := by
  norm_num

/-- L = log D, h = stable height, E accounts for all the displayed errors. -/
theorem height_under_degree_bound {L h logμ θ E : ℝ}
    (lower : 2*h + (3/2)*L ≤ logμ + E) (upper : logμ ≤ θ*L) :
    h ≤ (θ/2 - 3/4)*L + E/2 := by linarith only [lower, upper]

theorem strict_threshold (θ : ℝ) :
    θ/2 - 3/4 < 1/3 ↔ θ < 13/6 := by constructor <;> intro H <;> linarith

/-- Convert an exponent on the square-root degree or the full degree of the
surface polarization to an exponent on its elementary divisor. -/
theorem surface_degree_conventions (θ : ℝ) :
    (θ/2 < 13/6 ↔ θ < 13/3) ∧ (θ/4 < 13/6 ↔ θ < 26/3) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem surface_degree_floors :
    (2:ℝ) < 2*(5/3) ∧ (2:ℝ) < 4*(5/3) ∧
    (14:ℕ)^2 = 196 ∧ (14:ℕ)^4 = 38416 := by norm_num

/-- An exponent two gives log x ≤ (3/2)log D plus explicit error terms. -/
theorem standard_power {X L h logμ E F : ℝ}
    (lower : 2*h + (3/2)*L ≤ logμ + E) (upper : logμ ≤ 2*L)
    (arch : X ≤ 6*h + F) : X ≤ (3/2)*L + 3*E + F := by
  linarith only [lower, upper, arch]

/-- Exceptional condition 2 log D ≤ log x + K. A positive left-hand
coefficient proves boundedness whenever the errors are sublinear. -/
theorem exceptional_budget {X L h logμ θ E F K : ℝ}
    (lower : 2*h + (3/2)*L ≤ logμ + E) (upper : logμ ≤ θ*L)
    (arch : X ≤ 6*h + F) (exceptional : 2*L ≤ X + K) :
    (13/2 - 3*θ)*L ≤ 3*E + F + K := by
  linarith only [lower, upper, arch, exceptional]

/-- Instantiate the height transfer on an actual exceptional prime. The two
analytic inequalities and their errors appear as explicit hypotheses. -/
theorem exceptional_prime_budget {x p D Y : ℕ} (hx : 0 < x) (hD : 0 < D)
    (hp : p.Prime) (hs : Squarefree D) (kernel : 169*x^2+1 = D*Y^2)
    (square : p^2 ∣ 169*x^2+1) (large : x^3 ≤ p^4)
    {h logμ θ E F : ℝ}
    (lower : 2*h+(3/2)*Real.log D ≤ logμ+E) (upper : logμ ≤ θ*Real.log D)
    (arch : Real.log x ≤ 6*h+F) :
    (13/2-3*θ)*Real.log D ≤ 3*E+F+2*Real.log 170 := by
  have size := BenchmarkDescent.exceptional_prime_bounds_kernel hx hp hs kernel square large
  have hsize : (D:ℝ)^2 ≤ (170:ℝ)^2*x := by exact_mod_cast size
  have hpos : (0:ℝ) < D := by exact_mod_cast hD
  have xpos : (0:ℝ) < x := by exact_mod_cast hx
  have logs := Real.log_le_log (by positivity : 0 < (D:ℝ)^2) hsize
  rw [Real.log_mul (by positivity) xpos.ne', Real.log_pow, Real.log_pow] at logs
  apply exceptional_budget lower upper arch
  simpa only [Nat.cast_ofNat, add_comm] using logs

theorem explicit_cutoff {L θ e C E F K : ℝ}
    (budget : (13/2-3*θ)*L ≤ 3*E+F+K)
    (error : 3*E+F+K ≤ e*L+C) (margin : 0 < 13/2-3*θ-e) :
    L ≤ C/(13/2-3*θ-e) := by
  apply (le_div_iff₀ margin).mpr
  linarith only [budget, error]

/-- Rewriting n/m = δ₀/(c² φ(d)) in power exponents, with N₀ of order d². -/
theorem elliptic_transfer (a : ℝ) :
    2*a-1 < 13/6 ↔ a < 19/12 := by constructor <;> intro H <;> linarith

/-- x ≤ const · D^(1/s) in the two-sided area estimate gives this degree slope. -/
theorem cofactor_exponent {s : ℝ} (hs : 0 < s) :
    3/2 + 1/(3*s) < 13/6 ↔ 1/2 < s := by
  have pos : 0 < 3*s := by positivity
  constructor
  · intro h
    have h' : (1:ℝ)/(3*s) < 2/3 := by linarith only [h]
    have hh := (div_lt_iff₀ pos).mp h'
    linarith only [hh]
  · intro h
    have h' : (1:ℝ)/(3*s) < 2/3 := (div_lt_iff₀ pos).mpr (by linarith only [h])
    linarith only [h']

/-- The two period and translation identities give an integral divisor of the
natural correspondence degree. Positive c and φ allow cancellation in ℕ. -/
theorem correspondence_divisibility {c φ d m n δ k : ℕ} (hc : 0 < c) (hφ : 0 < φ)
    (period : c^2*φ*n = m*δ) (translation : k*m = c^2*d*φ^2) :
    k*n = d*φ*δ := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < c^2*φ by positivity)
  calc
    c^2*φ*(k*n) = k*(c^2*φ*n) := by ring
    _ = k*m*δ := by rw [period]; ring
    _ = c^2*φ*(d*φ*δ) := by rw [translation]; ring

/-- In a tame quadratic extension a loss of one uniformizer still gives
an integral value if that value belongs to the rational base field. -/
theorem rational_tame_descent (v w : ℤ) (scaled : w = 2*v) (loss : -1 ≤ w) :
    0 ≤ v := by omega

/-- Fixed positive D and c send each benchmark input to an integral point
of one fixed nonsingular Mordell equation. -/
theorem mordell_point {D c W Y : ℤ} (kernel : D*Y^2 = c^2*W^6+1) :
    (D^2*c^2*Y)^2 = (D*c^2*W^2)^3+D^3*c^4 := by
  calc
    (D^2*c^2*Y)^2 = D^3*c^4*(D*Y^2) := by ring
    _ = _ := by rw [kernel]; ring

end QuarticBenchmark

#print axioms QuarticBenchmark.controls_repeat
#print axioms QuarticBenchmark.test_primes
#print axioms QuarticBenchmark.periods
#print axioms QuarticBenchmark.character_and_points
#print axioms QuarticBenchmark.coordinate_integral
#print axioms QuarticBenchmark.three_certificates
#print axioms QuarticBenchmark.height_under_degree_bound
#print axioms QuarticBenchmark.strict_threshold
#print axioms QuarticBenchmark.surface_degree_conventions
#print axioms QuarticBenchmark.surface_degree_floors
#print axioms QuarticBenchmark.standard_power
#print axioms QuarticBenchmark.exceptional_budget
#print axioms QuarticBenchmark.exceptional_prime_budget
#print axioms QuarticBenchmark.explicit_cutoff
#print axioms QuarticBenchmark.elliptic_transfer
#print axioms QuarticBenchmark.cofactor_exponent
#print axioms QuarticBenchmark.correspondence_divisibility
#print axioms QuarticBenchmark.rational_tame_descent
#print axioms QuarticBenchmark.mordell_point
