import WittFiveResidue
import WittFourFace

/-! # The degree restriction on a leading face -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] {p a b l D B e : ℕ}

variable [Fact p.Prime] [CharP k p] {N i : ℕ} {d : Exp} {I : Finset ℕ} {f : ℕ → MP k}

lemma Leading.hasse_gap (hl : Leading p N I f i d)
    (hdeg : (endPoly p N I f i d).natDegree ≤ i+p*b)
    (hD : d 0+D = a+b) (ha : a ≤ d 0)
    (hs : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ a)
    (hB : D+l+p^e < B)
    (hg : ∀ u ∈ endFace p N I f i d, deltaFace d u < B → deltaFace d u ≤ l) :
    a%p^(e+1) ≤ l+D := by
  by_cases hra : l ≤ a
  · let S := endFace p N I f i d
    let W (b : ℕ) (u : EndTerm) := faceCore b (deltaFace d u) ((f u.1).coeff u.2)
    let Q := ∑ u ∈ S, W a u
    let P := ∑ u ∈ S, if deltaFace d u ≤ l then W l u else 0
    have he : endPoly p N I f i d = X^i * (1+X^p)^(d 0-a) * expand k p Q := by
      unfold Q W S
      rw [hl.sumPieces ha hs,map_sum]
      simp_rw [faceCore_expand]
    have hn := hl.endPoly_ne
    rw [he] at hn hdeg
    have hQ := (mul_ne_zero_iff.mp hn).2
    rw [natDegree_mul (mul_ne_zero_iff.mp hn).1 hQ,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (unit_nonzero _),natDegree_X_pow,unit_degree,
      natDegree_expand,mul_comm Q.natDegree p] at hdeg
    have hb : b = (d 0-a)+D := by omega
    rw [hb,mul_add] at hdeg
    have hle : Q.natDegree ≤ D := Nat.le_of_mul_le_mul_left (by omega : p*Q.natDegree ≤ p*D)
      (Fact.out : p.Prime).pos
    apply hasse_residue hle (fun hz => hQ (by rw [hz,map_zero])) (P := P) _ hB
    · unfold P Q
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro u hu
      exact faceCore_cut _ hra (hg u hu)
    · apply natDegree_sum_le_of_forall_le
      intro u _
      split
      · next hu => exact faceCore_degree _ hu
      · simp
  · exact (Nat.mod_le ..).trans (by omega)

end ABCHeight.WittArc
