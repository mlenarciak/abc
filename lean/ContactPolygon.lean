import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A finite lattice-point bound for simultaneous contact at prime divisors.
Index the slopes in nonincreasing order. The nonnegative weights
δ are their successive drops, including the final drop to zero.
-/

namespace ContactPolygon
open Finset

section Profile

variable {ι : Type*} [LinearOrder ι] (s : Finset ι) (w δ : ι → ℝ)

def slope (j : ι) : ℝ := ∑ i ∈ s, if j ≤ i then δ i else 0

def width (i : ι) : ℝ := ∑ j ∈ s, if j ≤ i then w j else 0

def threshold (j : ι) : ℝ :=
  ∑ k ∈ s, w k * min (slope s δ j) (slope s δ k)

def energy : ℝ := ∑ j ∈ s, w j * threshold s w δ j

def envelope (b : ℝ) : ℝ :=
  ∑ i ∈ s, δ i * max (width s w i - b) 0

theorem slope_antitone (hδ : ∀ i ∈ s, 0 ≤ δ i) : Antitone (slope s δ) := by
  intro i j hij
  unfold slope
  apply sum_le_sum
  intro k hk
  by_cases hj : j ≤ k
  · rw [if_pos hj, if_pos (hij.trans hj)]
  · rw [if_neg hj]
    split
    · exact hδ k hk
    · exact le_rfl

theorem width_nonneg (hw : ∀ i ∈ s, 0 ≤ w i) (j : ι) : 0 ≤ width s w j := by
  apply sum_nonneg
  intro k hk
  split
  · exact hw k hk
  · exact le_rfl

theorem width_le (hw : ∀ i ∈ s, 0 ≤ w i) (j : ι) :
    width s w j ≤ ∑ i ∈ s, w i := by
  apply sum_le_sum
  intro k hk
  split
  · exact le_rfl
  · exact hw k hk


theorem threshold_eq (hδ : ∀ i ∈ s, 0 ≤ δ i) (j : ι) :
    threshold s w δ j = ∑ i ∈ s, if j ≤ i then δ i * width s w i else 0 := by
  have eh (k : ι) : min (slope s δ j) (slope s δ k) = slope s δ (max j k) := by
    rcases le_total j k with h | h
    · rw [max_eq_right h, min_eq_right (slope_antitone s δ hδ h)]
    · rw [max_eq_left h, min_eq_left (slope_antitone s δ hδ h)]
  unfold threshold
  simp only [eh]
  simp only [slope, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : j ≤ i
  · rw [if_pos h]
    unfold width
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp [h, mul_comm]
  · simp [h]

theorem sum_swap (f : ι → ℝ) :
    (∑ j ∈ s, w j * ∑ i ∈ s, if j ≤ i then f i else 0) =
      ∑ i ∈ s, f i * width s w i := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold width
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : j ≤ i <;> simp [h, mul_comm]

theorem height_eq :
    (∑ j ∈ s, w j * slope s δ j) = ∑ i ∈ s, δ i * width s w i :=
  sum_swap s w δ

theorem energy_eq (hδ : ∀ i ∈ s, 0 ≤ δ i) :
    energy s w δ = ∑ i ∈ s, δ i * width s w i ^ 2 := by
  unfold energy
  simp only [threshold_eq s w δ hδ]
  rw [sum_swap s w (fun i => δ i * width s w i)]
  apply sum_congr rfl
  intro i _
  ring


theorem support_le (hδ : ∀ i ∈ s, 0 ≤ δ i) (j : ι) (b : ℝ) :
    threshold s w δ j - slope s δ j * b ≤ envelope s w δ b := by
  rw [threshold_eq s w δ hδ]
  unfold slope envelope
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : j ≤ i
  · rw [if_pos h, if_pos h, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hδ i hi)
  · rw [if_neg h, if_neg h, zero_mul, sub_zero]
    exact mul_nonneg (hδ i hi) (le_max_right _ _)

theorem outside (hw : ∀ i ∈ s, 0 ≤ w i) {b : ℝ} (hb : ∑ j ∈ s, w j ≤ b) :
    envelope s w δ b = 0 := by
  unfold envelope
  apply sum_eq_zero
  intro i _
  rw [max_eq_right (sub_nonpos.mpr ((width_le s w hw i).trans hb)), mul_zero]

end Profile

theorem tent_sum (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (∑ b ∈ range (m+1), max (x - b) 0) ≤ x + x^2/2 := by
  suffices hh : 2 * (∑ b ∈ range (m+1), max (x - b) 0) +
                  (max (x - m) 0)^2 ≤ 2*x + x^2 by
    nlinarith only [hh, sq_nonneg (max (x - m) 0)]
  induction m with
  | zero => simp [max_eq_left hx]
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    rcases le_total (x - (m + 1 : ℝ)) 0 with h | h
    · rw [max_eq_right h]
      nlinarith only [ih, sq_nonneg (max (x - m) 0)]
    · have h' : (0 : ℝ) ≤ x - m := by linarith
      rw [max_eq_left h]
      rw [max_eq_left h'] at ih
      nlinarith only [ih]


section Count

variable {ι : Type*} [LinearOrder ι] (s : Finset ι) (w δ : ι → ℝ)

theorem envelope_sum (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : ∀ i ∈ s, 0 ≤ δ i)
    (m : ℕ) :
    (∑ b ∈ range (m+1), envelope s w δ b) ≤
      (∑ j ∈ s, w j * slope s δ j) + energy s w δ / 2 := by
  rw [height_eq, energy_eq s w δ hδ, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  unfold envelope
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (tent_sum (width s w i) (width_nonneg s w hw i) m) (hδ i hi)
  linarith only [h]

theorem envelope_nonneg (hδ : ∀ i ∈ s, 0 ≤ δ i) (b : ℝ) :
    0 ≤ envelope s w δ b := by
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (hδ i hi) (le_max_right _ _)


def inside (a b : ℕ) : Prop :=
  ∃ j ∈ s, (a : ℝ) + slope s δ j * b < threshold s w δ j

theorem interior_le (hδ : ∀ i ∈ s, 0 ≤ δ i) {a b : ℕ}
    (h : inside s w δ a b) : (a : ℝ) < envelope s w δ b := by
  obtain ⟨j, _, hj⟩ := h
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr hj) (support_le s w δ hδ j b)

theorem column_bound (hδ : ∀ i ∈ s, 0 ≤ δ i)
    (C : Finset (ℕ × ℕ)) (hC : ∀ p ∈ C, inside s w δ p.1 p.2)
    (b : ℕ) :
    ((C.filter fun p => p.2 = b).card : ℝ) ≤ envelope s w δ b + 1 := by
  let B := C.filter fun p => p.2 = b
  change (B.card : ℝ) ≤ _
  by_cases hb : B.Nonempty
  · let A := B.image Prod.fst
    have ha : A.Nonempty := image_nonempty.mpr hb
    let a := A.max' ha
    have ham : a ∈ A := A.max'_mem ha
    have hh : (a : ℝ) < envelope s w δ b := by
      obtain ⟨p,hp,hpa⟩ := mem_image.mp ham
      obtain ⟨hp',hpb⟩ := mem_filter.mp hp
      rw [← hpa, ← hpb]
      exact interior_le s w δ hδ (hC p hp')
    have cinj : Set.InjOn Prod.fst (B : Set (ℕ × ℕ)) := by
      intro p hp z hz he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hz).2.symm)
    have hcard : B.card ≤ a+1 := by
      rw [← card_image_of_injOn cinj]
      have hsub : A ⊆ range (a+1) := by
        intro x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (A.le_max' x hx))
      simpa only [card_range] using card_le_card hsub
    have hc : (B.card : ℝ) ≤ a + 1 := by exact_mod_cast hcard
    linarith only [hh,hc]
  · rw [not_nonempty_iff_eq_empty.mp hb, card_empty, Nat.cast_zero]
    linarith only [envelope_nonneg s w δ hδ b]


/-- The weighted two-dimensional simplex count, with total error
linear in the two intercepts and independent of the number of slopes. -/
theorem contact_count (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : ∀ i ∈ s, 0 ≤ δ i)
    (C : Finset (ℕ × ℕ)) (hC : ∀ p ∈ C, inside s w δ p.1 p.2) :
    (C.card : ℝ) ≤ energy s w δ / 2 + (∑ j ∈ s, w j * slope s δ j) +
      (∑ j ∈ s, w j) + 1 := by
  let B := insert 0 (C.image Prod.snd)
  have hb : B.Nonempty := ⟨0,mem_insert_self _ _⟩
  let m := B.max' hb
  have hm : (m : ℝ) ≤ ∑ j ∈ s, w j := by
    rcases mem_insert.mp (B.max'_mem hb) with hm | hm
    · change m = 0 at hm
      rw [hm, Nat.cast_zero]
      exact sum_nonneg hw
    · obtain ⟨p,hp,hpm⟩ := mem_image.mp hm
      change p.2 = m at hpm
      rw [← hpm]
      apply le_of_not_gt
      intro h
      have he := interior_le s w δ hδ (hC p hp)
      rw [outside s w δ hw h.le] at he
      exact (Nat.cast_nonneg p.1).not_gt he
  have hmap : ∀ p ∈ C, p.2 ∈ range (m+1) := by
    intro p hp
    have hh : p.2 ∈ B := mem_insert_of_mem (mem_image_of_mem Prod.snd hp)
    exact mem_range.mpr (Nat.lt_succ_of_le (B.le_max' p.2 hh))
  have hs := sum_le_sum (s:=range (m+1))
    (fun b _ => column_bound s w δ hδ C hC b)
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem hmap,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ] at hs
  linarith only [hs,hm,envelope_sum s w δ hw hδ m]


theorem energy_lower (hw : ∀ i ∈ s, 0 ≤ w i) {k : ℝ}
    (hk : ∀ i ∈ s, k ≤ slope s δ i) :
    k * (∑ j ∈ s, w j)^2 ≤ energy s w δ := by
  unfold energy threshold
  rw [sq, sum_mul, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc, mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [show k * w i * w j = w i * (w j * k) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_min (hk i hi) (hk j hj)) (hw j hj)) (hw i hi)

theorem energy_upper (hw : ∀ i ∈ s, 0 ≤ w i) :
    energy s w δ ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * slope s δ i) := by
  unfold energy threshold
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw j hj)

theorem threshold_scale (c : ℝ) (i : ι) :
    threshold s (fun j => c * w j) δ i = c * threshold s w δ i := by
  unfold threshold
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem energy_scale (c : ℝ) :
    energy s (fun j => c * w j) δ = c^2 * energy s w δ := by
  unfold energy
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [threshold_scale]
  ring

end Count


/-- Any finite nonnegative nonincreasing sequence has a nonnegative
drop representation, including ties. -/
theorem drops {ι : Type*} [LinearOrder ι] (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → r j ≤ r i) :
    ∃ δ : ι → ℝ, (∀ i ∈ s, 0 ≤ δ i) ∧ ∀ j ∈ s, slope s δ j = r j := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s hmin ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hmin a h)
    have hsub {i : ι} (h : i ∈ s) : i ∈ insert a s := mem_insert_of_mem h
    obtain ⟨δ,hδ,he⟩ := ih (fun i hi => hr i (hsub hi))
      (fun i hi j hj => hd i (hsub hi) j (hsub hj))
    let c := ∑ i ∈ s, δ i
    have hc : c ≤ r a := by
      by_cases hs : s.Nonempty
      · let b := s.min' hs
        have hb : b ∈ s := min'_mem s hs
        have hbc : slope s δ b = c := by
          apply sum_ite_of_true
          exact fun i hi => s.min'_le i hi
        rw [← hbc, he b hb]
        exact hd a (mem_insert_self _ _) b (hsub hb) (hmin b hb).le
      · have ht := hr a (mem_insert_self _ _)
        simpa [c, not_nonempty_iff_eq_empty.mp hs] using ht
    let δ' : ι → ℝ := fun i => if i = a then r a - c else δ i
    have hin (i : ι) (hi : i ∈ s) : δ' i = δ i := if_neg (hmin i hi).ne'
    refine ⟨δ',?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [δ'] using sub_nonneg.mpr hc
      · rw [hin i hi]
        exact hδ i hi
    · intro j hj
      unfold slope
      rw [sum_insert ha]
      rcases mem_insert.mp hj with rfl | hj
      · have hsum : (∑ i ∈ s, if j ≤ i then δ' i else 0) = c := by
          apply sum_congr rfl
          intro i hi
          rw [if_pos (hmin i hi).le, hin i hi]
        rw [hsum]
        simp [δ']
      · rw [if_neg (hmin j hj).not_ge, zero_add, ← he j hj]
        apply sum_congr rfl
        intro i hi
        rw [hin i hi]


/-- The profile count in terms of the given ordered slopes, with no
auxiliary drop data in the hypotheses. -/
theorem profile_count {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → r j ≤ r i)
    (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, ∃ j ∈ s,
      (p.1 : ℝ) + r j * p.2 < ∑ k ∈ s, w k * min (r j) (r k)) :
    (C.card : ℝ) ≤
      (∑ j ∈ s, w j * ∑ k ∈ s, w k * min (r j) (r k)) / 2 +
      (∑ j ∈ s, w j * r j) + (∑ j ∈ s, w j) + 1 := by
  obtain ⟨δ,hδ,he⟩ := drops s r hr hd
  have ht (j : ι) (hj : j ∈ s) :
      threshold s w δ j = ∑ k ∈ s, w k * min (r j) (r k) := by
    unfold threshold
    apply sum_congr rfl
    intro k hk
    rw [he j hj, he k hk]
  have hi : ∀ p ∈ C, inside s w δ p.1 p.2 := by
    intro p hp
    obtain ⟨j,hj,h⟩ := hC p hp
    exact ⟨j,hj,by rwa [he j hj, ht j hj]⟩
  have h1 := contact_count s w δ hw hδ C hi
  have e1 : energy s w δ = ∑ j ∈ s, w j * ∑ k ∈ s, w k * min (r j) (r k) := by
    unfold energy
    apply sum_congr rfl
    intro j hj
    rw [ht j hj]
  have e2 : (∑ j ∈ s, w j * slope s δ j) = ∑ j ∈ s, w j * r j := by
    apply sum_congr rfl
    intro j hj
    rw [he j hj]
  rwa [e1,e2] at h1

theorem dimension_margin {d s E η : ℝ} (hd : 0 ≤ d) (he : 0 ≤ E)
    (hg : 2*s+4*d*η ≤ d*E) :
    2*d*η*E ≤ d*(E-η)^2 - 2*s*E := by
  have h := mul_le_mul_of_nonneg_right hg he
  have h' := mul_nonneg hd (sq_nonneg η)
  linarith only [h,h']

/-- If only some of the primary factors are used, their total degree
bounds the combined weight of all assigned primes. -/
theorem occupied_degree {ι : Type*} (I : Finset ι) (f m E : ι → ℝ)
    (hf : ∀ i ∈ I, 0 < f i) (hE : ∀ i ∈ I, 2 * m i ^ 2 ≤ E i)
    {s d η : ℝ} (hm : ∑ i ∈ I, m i = s)
    (hb : ∑ i ∈ I, E i / f i ≤ 2 * s / d + η) :
    s ^ 2 / (∑ i ∈ I, f i) ≤ s / d + η / 2 := by
  have hc := Finset.sq_sum_div_le_sum_sq_div I m hf
  rw [hm] at hc
  have hu : 2 * (∑ i ∈ I, m i ^ 2 / f i) ≤ ∑ i ∈ I, E i / f i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hE i hi) (hf i hi).le
  rw [mul_div_assoc] at hb
  linarith only [hc, hu, hb]

/-- At one prime the local inequality controls the selected degree fraction. -/
theorem one_prime {s d f k η σ : ℝ}
    (hs : 0 < σ) (hσ : σ ≤ s) (hd : 0 < d) (hf : 0 < f) (hfd : f ≤ d)
    (hη : 0 ≤ η) (h : s ^ 2 * k / f ≤ 2 * s / d + 2 * σ * η / d) :
    k / 2 * s ≤ f / d + η := by
  have hp := hs.trans_le hσ
  rw [← add_div, div_le_div_iff₀ hf hd] at h
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul hσ hfd hf.le hp.le) hη
  rw [← sub_le_iff_le_add, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h, h1]

end ContactPolygon
#print axioms ContactPolygon.support_le
#print axioms ContactPolygon.tent_sum
#print axioms ContactPolygon.envelope_sum
#print axioms ContactPolygon.energy_eq
#print axioms ContactPolygon.energy_scale
#print axioms ContactPolygon.energy_lower
#print axioms ContactPolygon.energy_upper
#print axioms ContactPolygon.contact_count
#print axioms ContactPolygon.drops
#print axioms ContactPolygon.profile_count
#print axioms ContactPolygon.dimension_margin

#print axioms ContactPolygon.occupied_degree
#print axioms ContactPolygon.one_prime
