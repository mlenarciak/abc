import TableLength

/-!
# Integer arithmetic for the starting tables

In a profile, `twiceOrigin` is twice the origin cost, `jump` the
step between successive groups of three labels, and `initial` the
starting average in units of 1/100. We use 10⁷ as the common scale.
-/

namespace ABCHeight.Descent.Check

structure Profile where
  twiceOrigin : ℕ
  g : ℕ
  jump : ℕ
  p : ℕ
  initial : ℕ

abbrev unit : ℕ := 10000000

def up (n d : ℕ) := (n+d-1)/d

/-- Numerator of `∑ (1 - 2*j*i/(r+2))₊` with common denominator `r+2`.
The sum stops at the last available pair of slots. -/
def ramp (r j : ℕ) : ℕ :=
  let t := min (r/2) ((r+2)/(2*j))
  t*(r+2) - j*t*(t+1)

def ramps (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ramps r n + ramp r (3*(n+1)+1)

/-- The short upper bound multiplied by `6*(r+2)`. -/
def numerator (v : Profile) (r : ℕ) : ℕ :=
  let N := r+2
  v.twiceOrigin*(3*r*N + min (3*N) (4*r)) +
    6 * (2*v.g*ramp r 1 + v.jump*ramps r (r/6))

/-- Ordinary weight bound rounded upwards. -/
def weight (v : Profile) (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 then v.twiceOrigin*unit/2 else up (unit*numerator v r) (6*(r+2))

/-- Prior bound on section i+1, in the same units. -/
def prior (v : Profile) (i : ℕ) : ℕ :=
  let j := i+1
  let c := j/2 + j%2
  (if j%2 = 0 then v.twiceOrigin*unit/2 else 0) +
    up (unit*c*v.twiceOrigin*v.p) (v.p-1)

def output (v : Profile) (i s : ℕ) :=
  min (prior v i) (s + up (2*weight v i) i)

def next (v : Profile) (i s : ℕ) :=
  up (i*s + output v i s) (i+1)

def average (v : Profile) : ℕ → ℕ
  | 0 | 1 | 2 => v.initial*100000
  | i+3 => next v (i+2) (average v (i+2))

def row (v : Profile) (a e i : ℕ) : Bool :=
  weight v i ≤ a*i + e ∧ (2 ≤ i → output v i (average v i) < 100*unit)

def rows (v : Profile) (a e : ℕ) : ℕ → Bool
  | 0 => row v a e 0
  | i+1 => rows v a e i && row v a e (i+1)

def passes (v : Profile) (a e base z : ℕ) : Prop :=
  2 ≤ base ∧ rows v a e base = true ∧ average v (base+1) ≤ z

instance (v : Profile) (a e base z : ℕ) : Decidable (passes v a e base z) := by
  unfold passes
  infer_instance

end ABCHeight.Descent.Check
