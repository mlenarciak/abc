import Mathlib.Tactic

/-!
Integral recurrences for distances to a rational square at a Pell
boundary. All identities before trace extraction are polynomial.
-/

namespace PellBoundary

variable {R : Type*} [CommRing R]

/-- Consecutive pairs (b_{j+1}, L_j). -/
def step (d C D q : R) (n : ℕ) : ℕ → R × R
  | 0 => (C, 1)
  | j+1 =>
    let w := step d C D q n j
    (C*w.1 + q^2*(-d)^(n-(j+1))*w.2, D*w.2+(-d)^(j+1)*w.1)

def b (d C D q : R) (n : ℕ) : ℕ → R
  | 0 => 1
  | j+1 => (step d C D q n j).1

def L (d C D q : R) (n j : ℕ) : R := (step d C D q n j).2

theorem surface (A a t q m d C : R) (n : ℕ)
    (hd : d = q^2*m-t^2) (ha : A^2-m*a^2 = -(-d)^(n+1))
    (hC : d*C = q*A+a*t) :
    d*(C*(q*A-a*t)-(a^2+q^2*(-d)^n)) = 0 := by
  rw [pow_succ] at ha
  linear_combination (q*A-a*t)*hC + q^2*ha - a^2*hd

theorem auxiliary (d C D a q : R) (n j : ℕ) (hj : j ≤ n)
    (h : C*D = a^2 + q^2*(-d)^n) :
    D*b d C D q n (j+1)-a^2*b d C D q n j =
      q^2*(-d)^(n-j)*L d C D q n j := by
  cases j with
  | zero =>
    simp [b, L, step]
    linear_combination h
  | succ i =>
    have he : n = n-(i+1)+(i+1) := by omega
    have hh : C*D = a^2+q^2*((-d)^(n-(i+1))*(-d)^(i+1)) := by
      rw [← pow_add, ← he]
      exact h
    change D*(C*(step d C D q n i).1+q^2*(-d)^(n-(i+1))*(step d C D q n i).2) -
      a^2*(step d C D q n i).1 =
      q^2*(-d)^(n-(i+1))*(D*(step d C D q n i).2+(-d)^(i+1)*(step d C D q n i).1)
    linear_combination (step d C D q n i).1 * hh

theorem recurrence (d C D a q : R) (n j : ℕ) (hj : j < n)
    (h : C*D = a^2 + q^2*(-d)^n) :
    d*b d C D q n (j+2) =
      a^2*b d C D q n j + (d*C-D)*b d C D q n (j+1) := by
  have H := auxiliary d C D a q n j hj.le h
  have he : n-j = n-(j+1)+1 := by omega
  rw [he, pow_succ] at H
  have hb : b d C D q n (j+2) = C*b d C D q n (j+1) +
      q^2*(-d)^(n-(j+1))*L d C D q n j := rfl
  rw [hb]
  linear_combination H

/-- No denominators occur at any intermediate stage. -/
theorem integral_power (d C D a q z : R) (n j : ℕ) (hj : j ≤ n)
    (h : C*D = a^2 + q^2*(-d)^n)
    (hz : z^2 = (d*C-D)*z + a^2*d) :
    (D+z)*z^(j+1) =
      d^(j+1)*(a^2*b d C D q n j + b d C D q n (j+1)*z) := by
  induction j with
  | zero =>
    change (D+z)*z^1 = d^1*(a^2*1+C*z)
    linear_combination hz
  | succ j ih =>
    have hb := recurrence d C D a q n j hj h
    have ih' := ih (by omega)
    rw [pow_succ z (j+1), ← mul_assoc, ih', pow_succ d (j+1)]
    linear_combination d^(j+1)*b d C D q n (j+1)*hz - d^(j+1)*z*hb

def polyTrace (d C D a q : R) (n : ℕ) : R :=
  (-1)^(n+1)*(2*a^2*b d C D q n n+(d*C-D)*b d C D q n (n+1))

/-- Sum the equations at the two conjugate values of z. -/
theorem trace {K : Type*} [CommRing K] [IsDomain K]
    (d C D a q z z' U : K) (n : ℕ) (hd : d ≠ 0)
    (h : C*D = a^2 + q^2*(-d)^n)
    (hz : z^2 = (d*C-D)*z + a^2*d)
    (hz' : z'^2 = (d*C-D)*z' + a^2*d) (hs : z+z' = d*C-D)
    (ht : (D+z)*z^(n+1)+(D+z')*z'^(n+1) = (-d)^(n+1)*(2*q*a^(n+1)*U)) :
    polyTrace d C D a q n = 2*q*a^(n+1)*U := by
  rw [integral_power d C D a q z n n le_rfl h hz,
      integral_power d C D a q z' n n le_rfl h hz'] at ht
  apply mul_left_cancel₀ (pow_ne_zero (n+1) (neg_ne_zero.mpr hd))
  unfold polyTrace
  rw [← mul_assoc, ← mul_pow, neg_mul_neg, mul_one]
  linear_combination ht - d^(n+1)*b d C D q n (n+1)*hs

end PellBoundary

#print axioms PellBoundary.surface
#print axioms PellBoundary.recurrence
#print axioms PellBoundary.integral_power
#print axioms PellBoundary.trace
