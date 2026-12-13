import CapWindow

/-! A rational implementation of the comparison. The first bound keeps
the logarithm at binary precision. The other attains the sharp uniform
comparison immediately above the floor. -/

namespace ABCHeight.Cap
open Real

variable {p q : ℕ}

def affineIndex (p q : ℕ) : ℕ :=
  max 19 ((346000*(p+q)+427711*p+200000*p-1)/(200000*p))

def searchIndex (p q : ℕ) : ℕ := min (affineIndex p q) (index p q)

theorem search_examples :
    searchIndex 1 1 = 19 ∧ searchIndex 1 10 = 22 ∧ searchIndex 1 15 = 30 ∧
    searchIndex 1 63 = 112 ∧ searchIndex 1 127 = 221 ∧
    searchIndex 1 100 = 175 ∧ searchIndex 1 1000 = 1705 := by
  decide +kernel

theorem affine_eq (hp : 0 < p) (hq : 0 < q) :
    affineIndex p q = max 19 ⌈1.73*radius ((p:ℝ)/q) + 2.138555⌉₊ := by
  have he : 1.73*radius ((p:ℝ)/q) + 2.138555 =
      ((346000*(p+q)+427711*p:ℕ):ℝ) / ((200000*p:ℕ):ℝ) := by
    unfold radius
    push_cast
    field_simp
    ring
  rw [he,affineIndex]
  congr 1
  symm
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀' (by positivity), ← Nat.cast_mul, Nat.cast_le,
    ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul (by positivity : 0 < 200000*p)]

lemma log_allowance {d : ℝ} (hd : 8 < d) {k : ℕ} (hk : d ≤ 2^k) :
    score (d + 0.000001) ≤ 1.698918*d + 0.180002*k + 1.85013 := by
  have hd0 : 0 < d := by linarith
  have h4 : 4 ≤ k := by
    by_contra! h
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k ≤ 3 by omega)
    norm_num at hu
    linarith
  have hl := Real.log_le_log hd0 hk
  rw [Real.log_pow] at hl
  have ht := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < (d+0.000001)/d by positivity)
  rw [Real.log_div (by positivity) hd0.ne'] at ht
  have hi : (d+0.000001)/d ≤ 1 + 1/8000000 :=
    (div_le_iff₀ hd0).mpr (by linarith only [hd])
  unfold score
  linarith only [hl,ht,hi,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg k),show (4:ℝ) ≤ k by exact_mod_cast h4]

theorem power_le_index (hp : 0 < p) (hq : 0 < q) :
    powerIndex ((p:ℝ)/q) ≤ index p q := by
  rw [powerIndex,clock_spec]
  refine ⟨le_max_left .., ?_⟩
  have he : radius ((p:ℝ)/q) = ((p:ℝ)+q)/p := by
    unfold radius
    field_simp
    ring
  by_cases hd : 8 < radius ((p:ℝ)/q)
  · rw [he] at hd ⊢
    have h : (numerator p q - 1) / (1000000 * p) < index p q :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
    have h₁ := (Nat.div_lt_iff_lt_mul (by omega : 0 < 1000000*p)).mp h
    have h₂ : numerator p q ≤ index p q * (1000000*p) := by omega
    unfold numerator at h₂
    have h₃ : (1698918:ℝ) * (p+q) + (180002 * bits p q + 1850130)*p ≤
        index p q * (1000000*p) := by exact_mod_cast h₂
    have hpos : (0:ℝ) < p := by positivity
    have hu : ((p:ℝ)+q)/p ≤ 2 ^ bits p q :=
      (div_le_iff₀ hpos).mpr (by exact_mod_cast bits_spec (q := q) hp)
    refine (log_allowance hd hu).trans ?_
    field_simp
    linarith only [h₃]
  have h := score_le (x := radius ((p:ℝ)/q)+0.000001)
    (d := radius ((p:ℝ)/q))
    (by linarith only [radius_one (show 0 < (p:ℝ)/q by positivity)]) le_rfl
  rw [max_eq_left (by linarith only [hd] : 1.73*radius ((p:ℝ)/q) + 2.138555 ≤ 19)] at h
  exact h.le.trans (by exact_mod_cast (show 19 ≤ index p q from le_max_left ..))

theorem search_ok (hp : 0 < p) (hq : 0 < q) :
    powerIndex ((p:ℝ)/q) ≤ searchIndex p q := by
  rw [searchIndex,affine_eq hp hq]
  exact le_min (discount_index (radius_one (by positivity)).le) (power_le_index hp hq)

theorem compare_search (hp : 0 < p) (hq : 0 < q) :
    let d := radius ((p:ℝ)/q)
    6736 * searchIndex p q < former (d+1) ∧
      (19 < searchIndex p q → 34388 * searchIndex p q < former (d+1)) := by
  intro d
  have hd : 1 < d := radius_one (by positivity)
  have he : 64000*(d+1) ≤ former (d+1) := Nat.le_ceil _
  have hu : searchIndex p q ≤ max 19 ⌈1.73*d + 2.138555⌉₊ := by
    rw [searchIndex,affine_eq hp hq]
    exact min_le_left ..
  by_cases hm : 19 < searchIndex p q
  · have hh : searchIndex p q ≤ ⌈1.73*d + 2.138555⌉₊ := by omega
    have hh' : (searchIndex p q:ℝ) < 1.73*d + 2.138555 + 1 :=
      lt_of_le_of_lt (by exact_mod_cast hh) (Nat.ceil_lt_add_one (by linarith))
    have hb : (34388:ℝ) * searchIndex p q < former (d+1) := by
      have hu₁ : (20:ℝ) ≤ searchIndex p q := by exact_mod_cast (show 20 ≤ searchIndex p q by omega)
      linarith only [hh',he,hu₁]
    have hn : 34388 * searchIndex p q < former (d+1) := by exact_mod_cast hb
    exact ⟨by omega, fun _ => hn⟩
  have hh : (128000:ℝ) < former (d+1) := by linarith
  have hh' : 128000 < former (d+1) := by exact_mod_cast hh
  exact ⟨by omega, fun h => (hm h).elim⟩

theorem sharp_search :
    searchIndex 100000 1 = 19 ∧
    former (radius ((100000:ℝ)/1)+1) = 128001 ∧
    searchIndex 100000 874656 = 20 ∧
    former (radius ((100000:ℝ)/874656)+1) = 687780 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,?_⟩ <;> unfold former radius <;> norm_num

#print axioms search_examples
#print axioms search_ok
#print axioms compare_search
#print axioms sharp_search

end ABCHeight.Cap
