import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-!
Addition chains in the sublattice interpolation argument.
These identities work in any commutative multiplicative monoid, in particular
in the quotient of a polynomial ring by the short list of probe relations.
Coordinates are natural numbers so no negative powers are required.
-/

namespace BinaryProbeRelations

variable {ι J G R : Type*} [Fintype ι] [Fintype J] [AddCommMonoid G] [CommMonoid R]

def ev (u : ι → R) (a : ι → ℕ) : R := ∏ i, (u i) ^ a i

theorem ev_add (u : ι → R) (a b : ι → ℕ) :
    ev u (a + b) = ev u a * ev u b := by
  simp only [ev, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- A chain starts at coordinate vectors and records a chosen addition
relation at each internal node. Repeated children implement doubling. -/
inductive Chain [DecidableEq ι] (π : (ι → ℕ) →+ G) (T : G → R) : (ι → ℕ) → Prop
  | axis (i : ι) : Chain π T (fun j => if i = j then 1 else 0)
  | join {a b} (ha : Chain π T a) (hb : Chain π T b)
      (step : T (π a + π b) = T (π a) * T (π b)) : Chain π T (a+b)

variable [DecidableEq ι] (u : ι → R) (π : (ι → ℕ) →+ G) (T : G → R)

theorem chain_inverse
    (axes : ∀ i, u i * T (π (fun j => if i = j then 1 else 0)) = 1)
    {a : ι → ℕ} (ha : Chain π T a) :
    ev u a * T (π a) = 1 := by
  induction ha with
  | axis i =>
      have h : ev u (fun j => if i = j then 1 else 0) = u i := by
        unfold ev
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      rw [h, axes i]
  | join ha hb step ia ib =>
      rw [ev_add, map_add, step, mul_mul_mul_comm, ia, ib, one_mul]

theorem periods
    (axes : ∀ i, u i * T (π (fun j => if i = j then 1 else 0)) = 1)
    (zero : T 0 = 1) {a : ι → ℕ} (ha : Chain π T a) (hπ : π a = 0) :
    ev u a = 1 := by
  simpa only [hπ, zero, mul_one] using chain_inverse u π T axes ha

omit [DecidableEq ι] in
theorem ev_smul (a : ι → ℕ) (n : ℕ) : ev u (n • a) = ev u a ^ n := by
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [succ_nsmul, ev_add, ih, pow_succ]

omit [DecidableEq ι] in
theorem ev_lattice (b : J → ι → ℕ) (m : J → ℕ)
    (hb : ∀ j, ev u (b j) = 1) :
    ev u (∑ j, m j • b j) = 1 := by
  suffices ∀ s : Finset J, ev u (∑ j ∈ s, m j • b j) = 1 from this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | @insert j s hj ih => rw [Finset.sum_insert hj, ev_add, ev_smul, hb, one_pow, ih, one_mul]

/-- Any nonnegative lift of a represented class obeys the long relation.
The displayed equality of nonnegative vectors is equality modulo the
integer span of the period vectors, with negative coefficients moved
to the other side. -/
theorem long_relation
    (axes : ∀ i, u i * T (π (fun j => if i = j then 1 else 0)) = 1)
    (zero : T 0 = 1) (b : J → ι → ℕ)
    (chains : ∀ j, Chain π T (b j)) (ker : ∀ j, π (b j) = 0)
    {a : ι → ℕ} (ha : Chain π T a) (v : ι → ℕ) (m n : J → ℕ)
    (hlift : v + ∑ j, m j • b j = a + ∑ j, n j • b j) :
    ev u v * T (π a) = 1 := by
  have hb : ∀ j, ev u (b j) = 1 := fun j =>
    periods u π T axes zero (chains j) (ker j)
  have he : ev u v = ev u a := by
    have h := congrArg (ev u) hlift
    simpa only [ev_add, ev_lattice u b m hb, ev_lattice u b n hb, mul_one] using h
  rw [he, chain_inverse u π T axes ha]

end BinaryProbeRelations
