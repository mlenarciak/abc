import PellQuotient
import Mathlib.Data.Real.Basic

/-!
Square classes of complementary divisors and the real bounds in
the two divisibility argument. The Subspace Theorem, the discriminant
argument and the specialization of polynomials remain written proofs.
-/
namespace TwoDivisibilities

private theorem reduce_power {R : Type} [Monoid R] (a : R)
    {k : ℕ} (h : a^k = 1) (n : ℕ) : a^n = a^(n%k) := by
  calc a^n = a^(n%k + k*(n/k)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

set_option maxHeartbeats 600000 in
private theorem obstruction25 :
    ∀ n r : Fin 5, ∀ u : ZMod 25,
      u^2 = (1+169*841^n.val)*(1+377*841^r.val) → n.val = 3 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem obstruction401 (r : Fin 5) (u : ZMod 401) :
    u^2 ≠ (1+169*841^3)*(1+377*841^r.val) := by
  letI : Fact (Nat.Prime 401) := ⟨by norm_num⟩
  have E : ∀ j : Fin 5, ((1+169*841^3)*(1+377*841^j.val) : ZMod 401)^200 = -1 :=
    by decide
  intro h
  have v := E r
  rw [← h, ←pow_mul] at v
  by_cases hu : u = 0
  · rw [hu,zero_pow (by decide)] at v
    exact (by decide : (0 : ZMod 401) ≠ -1) v
  · have hh : u^(2*200) = 1 := ZMod.pow_card_sub_one_eq_one hu
    exact (by decide : (1 : ZMod 401) ≠ -1) (hh.symm.trans v)

theorem obstruction_odd_odd (n r : ℕ) (u : ℤ) :
    u^2 ≠ (1+169*841^n)*(1+377*841^r) := by
  intro h
  let R : Fin 5 := ⟨r%5, Nat.mod_lt _ (by decide)⟩
  have E := congrArg (fun z : ℤ => (z : ZMod 25)) h
  push_cast at E
  rw [reduce_power _ (by decide : (841 : ZMod 25)^5 = 1) n,
      reduce_power _ (by decide : (841 : ZMod 25)^5 = 1) r] at E
  have hn : n%5 = 3 :=
    obstruction25 ⟨n%5,Nat.mod_lt _ (by decide)⟩ R u E
  have F := congrArg (fun z : ℤ => (z : ZMod 401)) h
  push_cast at F
  rw [reduce_power _ (by decide : (841 : ZMod 401)^5 = 1) n,
      reduce_power _ (by decide : (841 : ZMod 401)^5 = 1) r,hn] at F
  exact obstruction401 R u F

private theorem mixed16 :
    ∀ n : Fin 2, ∀ i j : Fin 4, ∀ u : ZMod 16,
       u^2 = (1+169*841^n.val)*(1+13^i.val*29^j.val) →
        i.val%2 = j.val%2 := by decide

private theorem parity {n i j : ℕ} {u : ℤ}
    (h : u^2 = (1+169*841^n)*(1+13^i*29^j)) :
    i%2 = j%2 := by
  have E := congrArg (fun z : ℤ => (z : ZMod 16)) h
  push_cast at E
  rw [reduce_power _ (by decide : (841 : ZMod 16)^2 = 1) n,
      reduce_power _ (by decide : (13 : ZMod 16)^4 = 1) i,
      reduce_power _ (by decide : (29 : ZMod 16)^4 = 1) j] at E
  have p := mixed16 ⟨n%2,Nat.mod_lt _ (by decide)⟩
      ⟨i%4,Nat.mod_lt _ (by decide)⟩ ⟨j%4,Nat.mod_lt _ (by decide)⟩ u E
  change i%4%2 = j%4%2 at p
  omega

/-- A proper positive divisor Y of 169·841^n cannot give 1+Y
in the rational square class of 1+169·841^n. -/
theorem square_class {m y z : ℤ} {i j n : ℕ} (hm : 0 < m)
    (hy : 0 < y) (hz : 0 < z) (hn : 0 < n) (hi : i ≤ 2)
    (hl : (13:ℤ)^i*29^j < 169*841^n)
    (hf : m*y^2 = 1+169*841^n)
    (hs : m*z^2 = 1+13^i*29^j) : False := by
  have E : (m*y*z)^2 = (1+169*841^n)*(1+13^i*29^j) := by
    rw [←hf,←hs]
    ring
  have hp := parity E
  rcases Nat.mod_two_eq_zero_or_one i with he|ho
  · let x := (13:ℤ)^(i/2)*29^(j/2)
    have hX : x^2 = 13^i*29^j := by
      unfold x
      rw [mul_pow,←pow_mul,←pow_mul,show i/2*2=i by omega,show j/2*2=j by omega]
    have hU : (13:ℤ)^2*(29^n)^2 = 169*841^n := by
      rw [←pow_mul,Nat.mul_comm n 2,pow_mul]
      norm_num
    have hu : x < 13*29^n := by
      by_contra! h
      have q := pow_le_pow_left₀ (show 0 ≤ (13:ℤ)*29^n by positivity) h 2
      rw [hX,mul_pow,hU] at q
      exact hl.not_ge q
    exact PellQuotient.no_smaller_x hm hy hz hn (show 0 < x by unfold x; positivity)
      hu hf (by rw [hX]; exact hs)
  · apply obstruction_odd_odd n (j/2) (m*y*z)
    have hX : (13:ℤ)^i*29^j = 377*841^(j/2) := by
      nth_rw 1 [show j=2*(j/2)+1 by omega]
      rw [show i=1 by omega,pow_one,pow_succ,pow_mul]
      norm_num
      ring
    rw [E,hX]
/-- The gap left by the two codimension costs is negative. -/
theorem free_obstruction {s w q : ℝ} (hs : 6 ≤ s)
    (hw : 32*s < 45*w) (hq : q ≤ 16-w)
    (h : s^2*q + 8*w^2 ≤ 8*s*q) (hp : 0 ≤ q) : False := by
  have hw' : 64/15 < w := by linarith
  have hq' : q < 176/15 := by linarith
  have h1 : 6*s*q ≤ s^2*q := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp
  have h2 : s*q < 4*w^2 := by
    nlinarith only [mul_lt_mul_of_pos_left hq' (show 0 < s by linarith),
      mul_lt_mul_of_pos_left hw' (show 0 < w by linarith),hw,
      show 0 < w by linarith]
  linarith

/-- At the two irreducibles the multiplicity constraints allow only
equal indices. The threshold uses the integrality of both indices. -/
theorem equal_indices {s w q : ℝ} {r b N : ℕ}
    (hs : 6 ≤ s) (hw : 32*s < 45*w) (hq : q ≤ 16-w)
    (hN : 0 < N) (hr : s*N = 16*r)
    (hb : w*N ≤ q*b)
    (hd : q*b*(b-1:ℝ) ≤ 16*r*(N-2*r:ℝ)) : b = r := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hw' : 64/15 < w := by linarith
  have hq' : q < 176/15 := by linarith
  have hlo : (32:ℝ)*r < 33*b := by
    nlinarith only [mul_lt_mul_of_pos_right hw hN',hr,hb,
      mul_le_mul_of_nonneg_right hq'.le (Nat.cast_nonneg (α := ℝ) b)]
  have he : 32*r < 33*b := by exact_mod_cast hlo
  have hr' : 0 < r := by
    have H : (0:ℝ) < r := by nlinarith
    exact_mod_cast H
  by_cases h : b ≤ 1
  · omega
  have hv : (0:ℝ) < b-1 := by
    have : (1:ℝ) < b := by exact_mod_cast Nat.lt_of_not_ge h
    linarith
  have hz : (64/15:ℝ)*N*(b-1:ℝ) < 4*N*r := by
    have H : (64/15:ℝ)*N < q*b :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hw' hN') hb
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right H hv)
    apply le_trans hd
    have : 6*(N:ℝ) ≤ 16*r := by nlinarith only [hr,mul_le_mul_of_nonneg_right hs hN'.le]
    nlinarith only [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) r)]
  have hi : (16:ℝ)*b < 15*r+16 := by
    apply lt_of_mul_lt_mul_left _ hN'.le
    linarith only [hz]
  have he' : 16*b < 15*r+16 := by exact_mod_cast hi
  omega

/-- Bounds for the specialization, cleared of denominators.
Here the normalized weights are q/16 and s/16. -/
theorem specialization {s w q : ℝ} {r N : ℕ}
    (hs : 6 ≤ s) (hw : 32*s < 45*w) (hq : q ≤ 16-w)
    (hN : 0 < N) (hr : s*N = 16*r)
    (hb : w*N ≤ q*r) :
    512 < 45*q ∧ q < 2*s ∧ 16*(N:ℝ) < (32+q)*r ∧ N < 3*r := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hr' : 0 < (r:ℝ) := by nlinarith
  have h1 : 512 < 45*q := by
    apply lt_of_mul_lt_mul_right _ hr'.le
    linarith only [mul_lt_mul_of_pos_right hw hN',hb,hr]
  have h2 : (6:ℝ)*N ≤ 16*r := by
    linarith only [mul_le_mul_of_nonneg_right hs hN'.le,hr]
  have h3 : (N:ℝ) < 3*r := by linarith
  refine ⟨h1, by linarith, ?_, by exact_mod_cast h3⟩
  linarith only [h2, mul_lt_mul_of_pos_right h1 hr',hr']

/-- The auxiliary divisibility in the complementary range. -/
theorem complementary {a b c d p m Q Y D : ℤ}
    (hf : m*p^2 = 1+Q*Y) (hp : D ∣ a*p-b) (hc : D ∣ c*Q-d) :
    D ∣ c*(m*b^2-a^2)-a^2*d*Y := by
  have E : c*(m*b^2-a^2)-a^2*d*Y =
      a^2*Y*(c*Q-d)-c*m*(a*p+b)*(a*p-b) := by
    linear_combination a^2*c*hf
  rw [E]
  exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hp _)

end TwoDivisibilities

#print axioms TwoDivisibilities.obstruction_odd_odd
#print axioms TwoDivisibilities.square_class
#print axioms TwoDivisibilities.free_obstruction
#print axioms TwoDivisibilities.equal_indices
#print axioms TwoDivisibilities.specialization
#print axioms TwoDivisibilities.complementary
