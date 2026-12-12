import Mathlib.Tactic

/-!
Finite comparisons for the elliptic gcd mean estimate. The formal group,
height estimates, interpolation and elimination are written arguments.
-/

namespace EllipticMean

open Finset

/-- Two visits to one formal depth differ by an element of the return subgroup.
Consequently a depth with no positive return up to M occurs at most once
at a given evaluation index r. This also covers a trivial return subgroup. -/
theorem one_visit (U : AddSubgroup ℤ) (visit : ℤ → Prop) (r : ℤ) (M : ℕ)
    (hdiff : ∀ i j, visit i → visit j → i-j ∈ U)
    (hfirst : ∀ t : ℕ, 0 < t → t ≤ M → (t:ℤ) ∉ U)
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M)
    (hvi : visit (r+i)) (hvj : visit (r+j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := hdiff _ _ hvj hvi
    rw [show r+(j:ℤ)-(r+(i:ℤ)) = ((j-i:ℕ):ℤ) by omega] at hh
    exact False.elim (hfirst _ (by omega) (by omega) hh)
  · exact h
  · have hh := hdiff _ _ hvi hvj
    rw [show r+(i:ℤ)-(r+(j:ℤ)) = ((i-j:ℕ):ℤ) by omega] at hh
    exact False.elim (hfirst _ (by omega) (by omega) hh)

/-- Pay once per level. Each level with positive weight can be assigned
to at most one index at this evaluation. -/
theorem levels {ι α : Type*} (I : Finset ι) (P : Finset α)
    (v : α → ι → ℝ) (cost : α → ℝ)
    (h : ∀ p ∈ P, 0 ≤ cost p)
    (hv : ∀ p ∈ P, ∀ i ∈ I, v p i ≤ cost p)
    (unique : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, v p i ≠ 0 → v p j ≠ 0 → i = j) :
    ∑ i ∈ I, ∑ p ∈ P, v p i ≤ ∑ p ∈ P, cost p := by
  classical
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  by_cases hh : ∃ i ∈ I, v p i ≠ 0
  · obtain ⟨i,hi,hi'⟩ := hh
    rw [sum_eq_single_of_mem i hi]
    · exact hv p hp i hi
    · exact fun j hj hji => by
        by_contra hn
        exact hji (unique p hp j hj i hi hn hi')
  · push Not at hh
    rw [sum_eq_zero hh]
    exact h p hp

/-- The nonzero evaluations cover at least half the shifts for each index.
The per-evaluation size bound is the high-level contribution in (6). -/
theorem double_count {ι α : Type*} [DecidableEq α] (I : Finset ι) (R : Finset α)
    (good : ι → Finset α) (w : ι → ℝ) (E : α → ℝ) (M : ℕ)
    (hn : ∀ i ∈ I, 0 ≤ w i) (hs : ∀ i ∈ I, good i ⊆ R)
    (half : ∀ i ∈ I, M ≤ 2*(good i).card)
    (bound : ∀ r ∈ R, ∑ i ∈ I, (if r ∈ good i then w i else 0) ≤ E r) :
    (M:ℝ) * (∑ i ∈ I, w i) ≤ 2 * ∑ r ∈ R, E r := by
  have hh := sum_le_sum bound
  rw [sum_comm] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs i hi), sum_const, nsmul_eq_mul,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn i hi)
  exact_mod_cast half i hi

#print axioms one_visit
#print axioms levels
#print axioms double_count

/-- Right endpoints of pairs of zeros at a fixed distance. -/
def endpoints (Z : Finset ℕ) (l : ℕ) :=
  Z.filter (fun z => l ≤ z ∧ z-l ∈ Z)

/-- In an interval of M integers, discard one endpoint for each close pair
whose difference avoids the exceptional list. Each block then contains
at most one more remaining zero than the size of that list. -/
theorem zero_count (Z E : Finset ℕ) (M L : ℕ) (hL : 0 < L)
    (hz : Z ⊆ range M) :
    Z.card ≤ (M/L+1)*(E.card+1) +
        ∑ l ∈ Icc 1 L \ E, (endpoints Z l).card := by
  let bad := (Icc 1 L \ E).biUnion (endpoints Z)
  let live := Z \ bad
  have hb : bad.card ≤ ∑ l ∈ Icc 1 L \ E, (endpoints Z l).card := card_biUnion_le
  have hcov : Z ⊆ live ∪ bad := by
    intro z h
    by_cases h' : z ∈ bad
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩)
  have he : live ⊆ Z := sdiff_subset
  have hblocks : Set.MapsTo (fun (z : ℕ) => z/L) ↑live ↑(range (M/L+1)) := by
    intro z h
    have hu := mem_range.mp (hz (he h))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu.le))
  have hmax : ∀ b : ℕ, (live.filter (fun z => z/L = b)).card ≤ E.card+1 := by
    intro b
    let W := live.filter (fun z => z/L = b)
    change W.card ≤ _
    rcases W.eq_empty_or_nonempty with h|h
    · simp [h]
    let t := W.min' h
    have ht : t ∈ W := min'_mem W h
    have hmin : ∀ z ∈ W, t ≤ z := fun z h' => min'_le W z h'
    have hmem : ∀ z ∈ W, z-t ∈ insert 0 E := by
      intro z h'
      by_cases hzt : z = t
      · simp [hzt]
      obtain ⟨hlz,hzb⟩ := mem_filter.mp h'
      obtain ⟨hlt,htb⟩ := mem_filter.mp ht
      have hdiff : z-t ≤ L := by
        have h₁ := Nat.mod_add_div z L
        have h₂ := Nat.mod_add_div t L
        have h₃ := Nat.mod_lt z hL
        rw [hzb] at h₁
        rw [htb] at h₂
        omega
      apply mem_insert_of_mem
      by_contra hn
      have hdist : z-t ∈ Icc 1 L \ E :=
        mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by have := hmin z h'; omega, hdiff⟩, hn⟩
      have hend : z ∈ endpoints Z (z-t) := by
        refine mem_filter.mpr ⟨he hlz, Nat.sub_le _ _, ?_⟩
        rw [Nat.sub_sub_self (hmin z h')]
        exact he hlt
      exact (mem_sdiff.mp hlz).2 (mem_biUnion.mpr ⟨z-t,hdist,hend⟩)
    have hi : Set.InjOn (fun (z : ℕ) => z-t) ↑W := by
      intro x hx y hy heq
      have hx' := hmin x hx
      have hy' := hmin y hy
      change x-t = y-t at heq
      omega
    exact (card_le_card_of_injOn _ (fun z hz' => hmem z hz') hi).trans (card_insert_le _ _)
  have hl : live.card ≤ (M/L+1)*(E.card+1) := by
    rw [card_eq_sum_card_fiberwise hblocks]
    apply (sum_le_sum (s:=range (M/L+1)) fun b _ => hmax b).trans
    simp
  exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add hl hb))

#print axioms zero_count

/-- Indexing one mass for each depth by its first positive return. -/
theorem sum_levels (y : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 y, ∑ a ∈ Ioc 0 y, if a ∣ n then w a else 0)
      = ∑ a ∈ Ioc 0 y, ((y/a : ℕ):ℝ)*w a := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

/-- Comparison with the harmonic sum in the low-height and final ranges of (16).
The factor two works even when the small-height range grows with the data. -/
theorem harmonic (y : ℕ) (w : ℕ → ℝ) (hw : ∀ a ∈ Ioc 0 y, 0 ≤ w a) :
    let T := ∑ a ∈ Ioc 0 y, ((y/a : ℕ):ℝ)*w a
    let B := (y:ℝ)*(∑ a ∈ Ioc 0 y, w a / a)
    T ≤ B ∧ B ≤ 2*T := by
  dsimp only
  rw [mul_sum, mul_sum]
  have h : ∀ a ∈ Ioc 0 y, ((y/a:ℕ):ℝ)*w a ≤ (y:ℝ)*(w a/a) ∧
      (y:ℝ)*(w a/a) ≤ 2*(((y/a:ℕ):ℝ)*w a) := by
    intro a ha
    obtain ⟨ha',hay⟩ := mem_Ioc.mp ha
    have hu : a ≤ y/a*a := by
      have hh := Nat.mul_le_mul_right a ((Nat.le_div_iff_mul_le ha').mpr
        (by simpa using hay : 1*a ≤ y))
      simpa using hh
    have hm : y ≤ 2*(y/a)*a := by
      have hl := Nat.mod_add_div y a
      rw [mul_comm a] at hl
      rw [mul_assoc]
      have ht := Nat.mod_lt y ha'
      omega
    have h₁ : ((y/a:ℕ):ℝ)*a ≤ y := by exact_mod_cast Nat.div_mul_le_self y a
    have h₂ : (y:ℝ) ≤ 2*((y/a:ℕ):ℝ)*a := by exact_mod_cast hm
    have hp : (0:ℝ) < a := by exact_mod_cast ha'
    rw [← mul_div_assoc]
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith only [mul_le_mul_of_nonneg_right h₁ (hw a ha)]
    · apply (div_le_iff₀ hp).mpr
      linarith only [mul_le_mul_of_nonneg_right h₂ (hw a ha)]
  exact ⟨sum_le_sum fun a ha => (h a ha).1, sum_le_sum fun a ha => (h a ha).2⟩

/-- Cost of all short return times on a translated interval. -/
theorem small_levels {L M : ℕ} (hm : M ≤ L) (w : ℕ → ℝ)
    (hw : ∀ a ∈ Ioc 0 M, 0 ≤ w a) :
    (∑ a ∈ Ioc 0 M, (1+(L:ℝ)/a)*w a) ≤ 2*L*(∑ a ∈ Ioc 0 M, w a/a) := by
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have h₁ : (0:ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
  have h₂ : (a:ℝ) ≤ L := by exact_mod_cast ((mem_Ioc.mp ha).2.trans hm)
  calc
    _ ≤ (2*((L:ℝ)/a))*w a := by
      apply mul_le_mul_of_nonneg_right _ (hw a ha)
      linarith [(le_div_iff₀ h₁).mpr (show (1:ℝ)*a ≤ L by simpa using h₂)]
    _ = _ := by ring

#print axioms sum_levels
#print axioms harmonic
#print axioms small_levels

/-- A fixed formal depth for each prime up to a given divisor specifies
an additive subgroup of indices. This implication uses no good reduction. -/
theorem strong_divisibility (G : ℕ → ℕ)
    (h : ∀ t : ℕ, ∃ U : AddSubgroup ℤ, ∀ n : ℕ, (n:ℤ) ∈ U ↔ t ∣ G n)
    (m n : ℕ) : Nat.gcd (G m) (G n) = G (Nat.gcd m n) := by
  have preserve : ∀ U : AddSubgroup ℤ, ∀ a b : ℕ, a ∣ b → (a:ℤ) ∈ U → (b:ℤ) ∈ U := by
    intro U a b hab ha
    obtain ⟨k,rfl⟩ := hab
    rw [Nat.cast_mul, mul_comm]
    simpa only [zsmul_eq_mul, Int.cast_id] using U.zsmul_mem ha (k:ℤ)
  apply Nat.dvd_antisymm
  · obtain ⟨U,hU⟩ := h (Nat.gcd (G m) (G n))
    have hm := (hU m).mpr (Nat.gcd_dvd_left _ _)
    have hn := (hU n).mpr (Nat.gcd_dvd_right _ _)
    apply (hU _).mp
    rw [Nat.gcd_eq_gcd_ab, mul_comm (m:ℤ), mul_comm (n:ℤ)]
    simpa only [zsmul_eq_mul, Int.cast_id] using
      U.add_mem (U.zsmul_mem hm (m.gcdA n)) (U.zsmul_mem hn (m.gcdB n))
  · obtain ⟨U,hU⟩ := h (G (Nat.gcd m n))
    have hg := (hU (Nat.gcd m n)).mpr dvd_rfl
    exact Nat.dvd_gcd ((hU _).mp (preserve U _ _ (Nat.gcd_dvd_left m n) hg))
      ((hU _).mp (preserve U _ _ (Nat.gcd_dvd_right m n) hg))

theorem translate {R : Type*} [CommRing R] (x y u v A B : R)
    (hx : y^2 = x^3+A*x+B) (hu : v^2 = u^3+A*u+B) :
    (y-v)^2-(x+u)*(x-u)^2 = (x+u)*(x*u+A)+2*B-2*v*y := by
  linear_combination hx + hu

#print axioms strong_divisibility
#print axioms translate

/-- Polynomial identity for the two successive doublings in (17). -/
theorem quartic_square {R : Type*} [CommRing R] (r s : R) :
    (r^4-s^4)^4+(4*r^2*s^2*(r^4+s^4))^2 = (r^8+6*r^4*s^4+s^8)^2 := by
  ring

/-- An abscissa in denominator form transfers both types of quartic factor. -/
theorem quartic_transfer {B h C d : ℕ} (hC : 4 ∣ C) (he : 4*d=B*h*C) : B*h ∣ d := by
  obtain ⟨q,hq⟩ := hC
  refine ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩
  rw [he,hq]
  ring

#print axioms quartic_square
#print axioms quartic_transfer
end EllipticMean
