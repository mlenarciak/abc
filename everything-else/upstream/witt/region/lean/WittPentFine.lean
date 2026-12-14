import WittPentDigits

/-!
# The correction for a single missing denominator

The normalized low symbol z has cost one on both sides. Writing
U−V=z², truncation of z(U−V)^d recovers the first fine positions.
-/

noncomputable section
namespace ABCHeight.WittArc.Pent

open Finset
variable {p v j : ℕ} {k : Type*} [Field k] {z U V : MP k}

def lastDigit {A : Type*} [CommRing A] (p v : ℕ) (z U V : A) :=
  z * ∑ t ∈ range (fine p v), U^(dDigit p-t)*(-V)^t*(↑((dDigit p).choose t) : A)

lemma lastDigit_map {A B : Type*} [CommRing A] [CommRing B]
    (ϕ : A →+* B) (p v : ℕ) (z U V : A) :
    ϕ (lastDigit p v z U V) = lastDigit p v (ϕ z) (ϕ U) (ϕ V) := by
  simp only [lastDigit,map_mul,map_sum,map_pow,map_neg,map_natCast]

lemma lastDigit_left (hz : Cost p 1 z) (hu : Cost p 1 U) (hv : Cost p 2 V) :
    Cost p v (lastDigit p v z U V) := by
  rw [lastDigit,mul_sum]
  apply Cost.sum
  intro t ht
  have hc := mem_range.mp ht
  unfold fine at hc
  by_cases hh : t ≤ dDigit p
  · exact (hz.mul (((hu.pow _).mul (hv.neg.pow _)).mul (Cost.cast _ _))).mono (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero,mul_zero]
    exact Cost.zero _ _

variable [Fact p.Prime]

lemma lastDigit_right (hvp : v < p) (hw : 0 < fine p v)
    (hz : Cost p 1 z) (hu : Cost p 2 U) (hv : Cost p 1 V)
    (he : U-V=z^2) :
    Cost p (p-fine p v) (z^p-lastDigit p v z U V) := by
  have hd := (fine_shape hvp hw).2
  let f (t : ℕ) := U^(dDigit p-t)*(-V)^t*(↑((dDigit p).choose t) : MP k)
  have hc : z^p = z * ∑ t ∈ range (dDigit p+1), f t := by
    conv_lhs => rw [hd,pow_succ',pow_mul,← he,sub_eq_add_neg,add_comm]
    rw [add_pow]
    unfold f
    apply congrArg (z * ·)
    apply sum_congr rfl
    intro t _
    rw [mul_comm ((-V)^t)]
  have hs : range (fine p v) ⊆ range (dDigit p+1) := range_mono (by unfold fine; omega)
  have ht := sum_sdiff hs (f := f)
  rw [hc,← ht]
  change Cost p _ (z*(_+_)-z*∑ t ∈ range (fine p v), f t)
  rw [mul_add,add_sub_cancel_right,mul_sum]
  apply Cost.sum
  intro t ht
  obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp ht
  have hlo := mem_range.mp hl
  have hhi : fine p v ≤ t := le_of_not_gt (fun h => hr (mem_range.mpr h))
  exact (hz.mul (((hu.pow _).mul (hv.neg.pow _)).mul (Cost.cast _ _))).mono (by omega)

end ABCHeight.WittArc.Pent
