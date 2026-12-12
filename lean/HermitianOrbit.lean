import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
Selected algebraic and finite arguments for the pointwise elliptic gcd bounds.
The elliptic reduction, global heights, interpolation and asymptotic counts
are proved in the accompanying note.
-/

namespace HermitianOrbit

section Labels

variable {R : Type*} [CommRing R]

def N (a b : R) : R := a^2 + b^2

/-- Completion of the square with mixed coefficient u + i v.
The identity also holds modulo a composite integer. -/
theorem diagonalize (a c u v x y z w : R) :
    a * (a*N x y + c*N z w + 2*(u*(x*z+y*w)-v*(y*z-x*w))) =
      N (a*x + u*z + v*w) (a*y + u*w - v*z) + (a*c-N u v)*N z w := by
  unfold N
  ring

/-- On an ordinary line the imaginary part of the mixed product vanishes. -/
theorem cyclic (a b x y : R) :
    (a*y)*(b*x) - (a*x)*(b*y) = 0 := by
  ring

/-- A fixed invertible change in characteristic different from two sends
the ordinary determinant condition to the difference of two norms. -/
theorem line_to_norms (x y z w : R) :
    N (x-w) (y+z) - N (x+w) (y-z) = 4*(y*z-x*w) := by
  unfold N
  ring

/-- Multiplication by a common scalar multiplies both norms by its norm. -/
theorem scalar (s a b x y z w : R) :
    N (a*x-b*y) (a*y+b*x) + s*N (a*z-b*w) (a*w+b*z) =
      N a b * (N x y + s*N z w) := by
  unfold N
  ring

/-- The transformation with first column a+ib, c+id and second
column -s(c-id), a-ib preserves the norm congruence, including split p. -/
theorem quaternion (s a b c d x y z w : R) :
    N (a*x-b*y-s*(c*z+d*w)) (a*y+b*x-s*(c*w-d*z)) +
      s*N (c*x-d*y+a*z+b*w) (c*y+d*x+a*w-b*z) =
      (N a b + s*N c d) * (N x y + s*N z w) := by
  unfold N
  ring

/-- A two-term certificate for the product of the annihilator ideals.
It avoids gcd and lcm normalization issues, including at the prime above 2. -/
theorem opposite_divides {r n a b : R} (ha : a ∣ n) (hb : b ∣ n)
    (hu : a ∣ r - 1) (hv : b ∣ r + 1) : a*b ∣ 2*n := by
  have h₁ := mul_dvd_mul ha hv
  have h₂ := mul_dvd_mul hu hb
  rw [show 2*n = n*(r+1) - (r-1)*n by ring]
  exact dvd_sub h₁ h₂

end Labels

open Zsqrtd

/-- In the actual Gaussian integers, one annihilator has norm at most
twice the ordinary index in the opposite-sign case. -/
theorem opposite_norm {n : ℤ} (hn : 0 < n) {r a b : GaussianInt}
    (ha : a ∣ (n : GaussianInt)) (hb : b ∣ (n : GaussianInt))
    (hu : a ∣ r - 1) (hv : b ∣ r + 1) :
    norm a * norm b ≤ 4*n^2 ∧ (norm a ≤ 2*n ∨ norm b ≤ 2*n) := by
  have hd := opposite_divides ha hb hu hv
  rw [show 2*(n : GaussianInt) = ((2*n : ℤ) : GaussianInt) by push_cast; rfl] at hd
  obtain ⟨k,hk⟩ := hd
  have h : (2*n)*(2*n) = norm a * norm b * norm k := by
    have hh := congrArg norm hk
    rwa [norm_intCast,norm_mul,norm_mul] at hh
  have hlt : 0 < (2*n)*(2*n) := by positivity
  have hsmall : norm a * norm b ≤ 4*n^2 := by
    have hh := Int.le_of_dvd hlt (show norm a * norm b ∣ (2*n)*(2*n) from ⟨_,h⟩)
    linarith
  refine ⟨hsmall, ?_⟩
  by_contra! hbig
  have hgt := mul_lt_mul_of_pos_right hbig.1 (show 0 < 2*n by positivity)
  have hgt' := mul_lt_mul_of_pos_left hbig.2 (show 0 < norm a by linarith [hbig.1])
  linarith

section Translation

/-- The cocycle step of the Gaussian Kummer argument. A central scalar
acting by four makes every such cocycle a coboundary on a module
where multiplication by three is bijective. -/
theorem coboundary {G V : Type*} [Monoid G] [AddCommGroup V]
    (ρ : G → V →+ V) (c : G → V)
    (hc : ∀ g h, c (g*h) = c g + ρ g (c h))
    (z : G) (hz : ∀ g, z*g = g*z)
    (h4 : ∀ v, ρ z v = (4:ℕ) • v)
    (h3 : Function.Bijective (fun v : V => (3:ℕ) • v)) :
    ∃ t : V, ∀ g : G, c g = ρ g t - t := by
  obtain ⟨t,ht⟩ := h3.2 (c z)
  change (3:ℕ) • t = c z at ht
  refine ⟨t, fun g => h3.1 ?_⟩
  have hh : c z + ρ z (c g) = c g + ρ g (c z) := by
    rw [← hc, ← hc, hz g]
  rw [h4, ← ht, map_nsmul] at hh
  change (3:ℕ) • c g = (3:ℕ) • (ρ g t - t)
  calc
    _ = ((3:ℕ) • t + (4:ℕ) • c g) - c g - (3:ℕ) • t := by abel
    _ = _ := by rw [hh]; abel

end Translation

section HeightCount

open Finset

/-- An orbit escapes if its Galois-stable target has insufficient
total height for the disjoint transitive fibers. -/
theorem escape {ι X : Type*} [DecidableEq X] (I : Finset ι)
    (S : ι → Finset X) (B : Finset X) (h : X → ℝ)
    (hn : ∀ x, 0 ≤ h x)
    (hd : (I : Set ι).PairwiseDisjoint S)
    (stable : ∀ i ∈ I, ∀ x ∈ S i, x ∈ B → S i ⊆ B)
    {t : ℝ} (low : ∀ i ∈ I, t ≤ ∑ x ∈ S i, h x)
    (gap : ∑ x ∈ B, h x < I.card*t) :
    ∃ i ∈ I, ∀ x ∈ S i, x ∉ B := by
  by_contra! hbad
  have hsub : I.biUnion S ⊆ B := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,hy'⟩ := hbad i hi
    exact stable i hi y hy hy' hx'
  refine gap.not_ge ?_
  calc
    (I.card:ℝ)*t = ∑ _i ∈ I, t := by simp
    _ ≤ ∑ i ∈ I, ∑ x ∈ S i, h x := sum_le_sum low
    _ = ∑ x ∈ I.biUnion S, h x := (sum_biUnion hd).symm
    _ ≤ ∑ x ∈ B, h x := sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => hn x)

/-- If a fiber has one point per norm unit of k, its total cost
is independent of the denominator up to an additive term. -/
theorem fiber_cost {X : Type*} (S : Finset X) (h : X → ℝ)
    {U H D : ℝ} (hD : 0 < D) (hS : (S.card:ℝ) = D)
    (hsmall : D ≤ U^2*H) (cost : ∀ x ∈ S, D*h x ≤ U^2*H) :
    ∑ x ∈ S, (1+h x) ≤ 2*U^2*H := by
  have hg : ∑ x ∈ S, h x ≤ U^2*H := by
    apply le_of_mul_le_mul_left _ hD
    rw [mul_sum]
    calc
      _ ≤ ∑ _x ∈ S, U^2*H := sum_le_sum cost
      _ = _ := by simp [hS]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hS]
  linarith

end HeightCount

end HermitianOrbit
