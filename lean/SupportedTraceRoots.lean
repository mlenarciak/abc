import PellAppellWords

/-!
The large root for an alternating word, its exact scaling, and the
coefficient that prevents a vanishing error at the first resonance.
-/

namespace SupportedTraceRoots
open PellAppellWords

variable {K : Type*} [Field K]

theorem root_error (t y δ : K)
    (ht : t^2 - (1+(1-y)*δ)*t - y*δ = 0) :
    (t-1-δ)*(t+y*δ) = -y*δ^2 := by
  linear_combination ht

private theorem scale_root (a p v t y δ : K)
    (hd : y*δ*a^2*p = 1) (hv : (1-y)*δ*a*p = v)
    (ht : t^2 - (1+(1-y)*δ)*t - y*δ = 0) :
    (a*p*t)^2 = (a*p+v)*(a*p*t)+p := by
  linear_combination (a*p)^2*ht + a*p*t*hv + p*hd

/-- For y = 1/f and δ = f/(a² fᵏ), the normalized equation gives
the stated factorization and E² − T E = 1 for the digit product. -/
theorem signed_word (k : ℕ) (a f v t y δ : K) (hf : f ≠ 0) (ha : a ≠ 0)
    (hbase : f = 1+a*v) (hy : y*f = 1) (hd : δ*a^2*f^k = f)
    (ht : t^2 - (1+(1-y)*δ)*t - y*δ = 0) :
    let P := cont a f k k
    let D := wordPrefix a f k k 0 1
    let T := (a*f^k+v)*P+2*D
    let E := D+P*(a*f^k*t)
    E = a^(2*k+1)*f^(k^2)*t*(t+y*δ)^k ∧ E^2-T*E = 1 := by
  let s := a*f^k+v
  let P := cont a f k k
  let D := wordPrefix a f k k 0 1
  let C := wordPrefix a f k k 1 1
  let z := a*f^k*t
  have hs : 1+a*s = f+a^2*f^k := by
    dsimp only [s]
    linear_combination -hbase
  have h1 : y*δ*a^2*f^k = 1 := by linear_combination y*hd+hy
  have h2 : (1-y)*δ*a*f^k = v := by
    apply mul_left_cancel₀ ha
    linear_combination hd - h1 + hbase
  have hz : z^2=s*z+f^k := scale_root a (f^k) v t y δ h1 h2 ht
  change D+P*z = _ ∧ (D+P*z)^2 - (s*P+2*D)*(D+P*z) = 1
  constructor
  · have hscale : 1+a*z = a^2*f^k*(t+y*δ) := by
      dsimp only [z]
      linear_combination -h1
    have H : (1+a*z)^k = (z-s)*(D+P*z) := word_integral_power a f s z k hs hz
    apply mul_left_cancel₀ (pow_ne_zero k hf)
    calc
      f^k*(D+P*z) = (1+a*z)^k * z := by
        rw [H]
        linear_combination -(D+P*z)*hz
      _ = f^k*(a^(2*k+1)*f^(k^2)*t*(t+y*δ)^k) := by
        rw [hscale, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ, sq k]
        dsimp only [z]
        ring
  · have hw : P*C-D^2=1 ∧ s*D+C=f^k*P := pell a f s hf k hs
    linear_combination P^2*hz - P*hw.2 + hw.1

/-- The second correction at the potential exact cancellation
d hⁿ + b A = 0 has a strictly negative coefficient. -/
theorem residual (k : ℚ) (hk : 2 ≤ k) :
    let g := 1/(k+1)
    let c := -(1-g)*(1-g/2)
    let eb := (g-2)/(k+2)
    c-eb = -(2-g)*(k^2-2)/(2*(k+1)*(k+2)) ∧ c-eb < 0 := by
  dsimp only
  have hk1 : 0 < k+1 := by linarith
  have hk2 : 0 < k+2 := by linarith
  constructor
  · field_simp
    ring
  · field_simp
    nlinarith [show 4*k ≤ k^3 by
      nlinarith [mul_nonneg (show 0 ≤ k^2-4 by nlinarith) (show 0 ≤ k by linarith)]]

end SupportedTraceRoots

#print axioms SupportedTraceRoots.root_error
#print axioms SupportedTraceRoots.signed_word
#print axioms SupportedTraceRoots.residual
