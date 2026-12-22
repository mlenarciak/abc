import LatticeCount
import ConicCount
import TriangleSums

/-!
# An unconditional count of exceptions

For every t ≥ 2, the number of primitive unordered triangles of height
at most X with rad(x y (x+y)) < (x+y)^t is O(X^((t-1)/2+ε)).
The endpoint t=2 gives the exponent 1/2+ε. The underlying counting
argument for sums follows the lattice and conic split of D. M. Kane,
On the number of ABC solutions with restricted radical sizes, §§2–3.
Here both estimates are proved directly, including the spacing lemma
on conics and the version with a bound on the product of the radicals.
-/

namespace TriangleCount

open Finset
open UniqueFactorizationMonoid
open FreshFactor (sf)
open scoped Classical

variable {H K L k : ℕ} {u : Pair} {s : Finset Pair} {t ε : ℝ}

def factor (k : ℕ) :=
  8*divisorConstant ((k+1)*k)^3 * divisorConstant k + 2*divisorConstant k^5

theorem finite_estimate (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) (hH : H ≤ L^k)
    (hs : ∀ u ∈ s, Valid H u ∧ Thin K u) :
    s.card ≤ factor k * K * H * L^7 := by
  let P (u : Pair) := triple rho u ≤ H
  have ha := lattice_count (s := s.filter P) hk hH hK (by
    intro u hu
    obtain ⟨hu,hp⟩ := mem_filter.mp hu
    exact ⟨(hs u hu).1,(hs u hu).2,hp⟩)
  have hb := conic_count (s := s.filter (fun u => ¬ P u)) hk hH (by
    intro u hu
    obtain ⟨hu,hp⟩ := mem_filter.mp hu
    exact ⟨(hs u hu).1,(hs u hu).1.dichotomy.resolve_left hp⟩)
  let c := divisorConstant k
  let d := divisorConstant ((k+1)*k)
  calc
    _ = (s.filter P).card + (s.filter fun u => ¬ P u).card :=
      (card_filter_add_card_filter_not P).symm
    _ ≤ (d*L^2)^3 * (2*(4*K)) * (H*(c*L)) + (c*L)^4 * 2 * (H*(c*L)) := Nat.add_le_add ha hb
    _ = 8*d^3*c*K*H*L^7 + 2*c^5*H*L^5 := by ring
    _ ≤ 8*d^3*c*K*H*L^7 + 2*c^5*K*H*L^7 := by
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ hK)) (Nat.pow_le_pow_right hL (by decide))) _
    _ = _ := by unfold factor c d; ring

theorem small_thin (hu : Valid H u) (ht : 2 ≤ t) (h : Small t (A u) (B u))
    (hK : 2*(H:ℝ)^(t-2) ≤ K) : Thin K u := by
  let r : ℝ := (radical (product u) : ℕ)
  let a : ℝ := A u
  let b : ℝ := B u
  let c : ℝ := C u
  let l : ℝ := triple excess u
  have hc : 0 < c := by unfold c; exact_mod_cast hu.cpos
  have ha : 0 < a := by unfold a; exact_mod_cast hu.pos
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hab : c ≤ 2*b := by unfold c b C; exact_mod_cast (show A u+B u ≤ 2*B u by
    have := hu.le; omega)
  have he : r*l = a*b*c := by unfold r l a b c; exact_mod_cast hu.excess_eq
  have hrad : r < c^t := h
  have hh : c^t ≤ c^2 * (H:ℝ)^(t-2) := calc
    _ = c^2 * c^(t-2) := by
      rw [← Real.rpow_two,← Real.rpow_add hc]; congr 1; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow hc.le (by unfold c; exact_mod_cast hu.bound) (by linarith)
  have hh' : a ≤ (K:ℝ)*l := by
    apply le_of_mul_le_mul_right _ (show 0 < c^2 by positivity)
    calc
      _ = a*c*c := by ring
      _ ≤ a*(2*b)*c := by gcongr
      _ = 2*(r*l) := by rw [he]; ring
      _ ≤ 2*(c^2*(H:ℝ)^(t-2)*l) := by gcongr; exact hrad.le.trans hh
      _ = 2*(H:ℝ)^(t-2)*l*c^2 := by ring
      _ ≤ _ := by gcongr
  unfold a l at hh'
  unfold Thin
  exact_mod_cast hh'

private theorem root_scale (hk : 0 < k) (hH : 0 < H) :
    ∃ L : ℕ, 0 < L ∧ H ≤ L^k ∧ (L:ℝ) ≤ 2*(H:ℝ)^(1/(k:ℝ)) := by
  let z := (H:ℝ)^(1/(k:ℝ))
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hz : 1 ≤ z := Real.one_le_rpow hh (by positivity)
  have he : z^k=(H:ℝ) := by
    unfold z
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),div_mul_cancel₀ _ hk'.ne',Real.rpow_one]
  have hp := lt_of_lt_of_le zero_lt_one hz
  refine ⟨⌈z⌉₊,Nat.ceil_pos.mpr hp,?_,?_⟩
  · have hh' := pow_le_pow_left₀ hp.le (Nat.le_ceil z) k
    rw [he] at hh'
    exact_mod_cast hh'
  · change (⌈z⌉₊:ℝ) ≤ 2*z
    linarith only [hz,Nat.ceil_lt_add_one hp.le]

private theorem excess_scale (ht : 2 ≤ t) (hH : 0 < H) :
    ∃ K : ℕ, 0 < K ∧ 2*(H:ℝ)^(t-2) ≤ K ∧ (K:ℝ) ≤ 3*(H:ℝ)^(t-2) := by
  let z := (H:ℝ)^(t-2)
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hH) (by linarith)
  have hp : 0 < 2*z := by linarith
  refine ⟨⌈2*z⌉₊,Nat.ceil_pos.mpr hp,Nat.le_ceil _,?_⟩
  change (⌈2*z⌉₊:ℝ) ≤ 3*z
  linarith only [hz,Nat.ceil_lt_add_one hp.le]

/-- Kane's exponent for a single condition on the product of the radicals. -/
theorem sum_estimate (ht : 2 ≤ t) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ H : ℕ, 0 < H → ((sums t H).card : ℝ) ≤ D*(H:ℝ)^(t-1+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (7/ε)
  have hp : (0:ℝ) < k := lt_trans (by positivity) hk
  have h₇ : (1/(k:ℝ))*7 ≤ ε := by
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr (by linarith only [(div_lt_iff₀ hε).mp hk])
  have hk' : 0 < k := by exact_mod_cast hp
  have hf : 0 < factor k := by
    unfold factor
    have := constant_pos k
    positivity
  refine ⟨factor k*3*2^7,by positivity,fun H hH => ?_⟩
  obtain ⟨L,hL,hb,hL'⟩ := root_scale hk' hH
  obtain ⟨K,hK,hs,hK'⟩ := excess_scale ht hH
  have hc : ∀ u ∈ sums t H, Valid H u ∧ Thin K u := by
    intro u hu
    obtain ⟨ha,hab,hc,h₀,hw⟩ := (mem_filter.mp hu).2
    have h : Valid H u := ⟨ha,hab.le,hc,h₀⟩
    exact ⟨h,small_thin h ht hw hs⟩
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hh : (0:ℝ) < H := by positivity
  calc
    _ ≤ (factor k:ℝ)*K*H*(L:ℝ)^7 := by exact_mod_cast finite_estimate hk' hK hL hb hc
    _ ≤ (factor k:ℝ)*(3*(H:ℝ)^(t-2))*H*(2*(H:ℝ)^(1/(k:ℝ)))^7 := by gcongr
    _ = (factor k:ℝ)*3*2^7*(H:ℝ)^(t-2+1+(1/(k:ℝ))*7) := by
      rw [mul_pow,← Real.rpow_mul_natCast hh.le,Real.rpow_add hh,Real.rpow_add hh,Real.rpow_one]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hH' (by linarith only [h₇])) (by positivity)

/-- Unordered primitive triangles, with x+y as the height. -/
theorem triangle_estimate (ht : 2 ≤ t) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X →
      ((exceptions t X).card : ℝ) ≤ D*(X:ℝ)^((t-1)/2+ε) := by
  obtain ⟨C,hC,h⟩ := sum_estimate ht (show 0 < 2*ε by positivity)
  let e := (t-1)/2+ε
  have he : 0 < e := by unfold e; linarith
  refine ⟨C*4^e,by positivity,fun X hX => ?_⟩
  let H := Nat.sqrt (4*X)
  have hH : 0 < H := Nat.sqrt_pos.mpr (by positivity)
  have h₀ : (H:ℝ)^2 ≤ 4*(X:ℝ) := by exact_mod_cast Nat.sqrt_le' (4*X)
  calc
    _ ≤ ((sums t H).card:ℝ) := by exact_mod_cast count (by linarith : 9/8 ≤ t) X
    _ ≤ C*(H:ℝ)^(t-1+2*ε) := h H hH
    _ = C*((H:ℝ)^2)^e := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      push_cast
      rw [show t-1+2*ε=2*e by unfold e; ring]
    _ ≤ C*(4*(X:ℝ))^e := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]

theorem endpoint_count (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X →
      ((exceptions 2 X).card : ℝ) ≤ D*(X:ℝ)^(1/2+ε) := by
  simpa only [show ((2:ℝ)-1)/2=1/2 by norm_num] using triangle_estimate le_rfl hε

theorem delta_count {δ : ℝ} (hd : δ ≤ 1) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X →
      ((exceptions (3-δ) X).card : ℝ) ≤ D*(X:ℝ)^(1-δ/2+ε) := by
  simpa only [show ((3:ℝ)-δ-1)/2=1-δ/2 by ring] using
    triangle_estimate (show 2 ≤ 3-δ by linarith) hε

end TriangleCount

#print axioms TriangleCount.finite_estimate
#print axioms TriangleCount.small_thin
#print axioms TriangleCount.sum_estimate
#print axioms TriangleCount.triangle_estimate
#print axioms TriangleCount.endpoint_count
#print axioms TriangleCount.delta_count
