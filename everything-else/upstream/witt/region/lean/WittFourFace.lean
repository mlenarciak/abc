import WittFourDerivative
import Mathlib.Algebra.Polynomial.Expand

/-! # The residue restriction from any sufficiently long missing interval -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] {p a b l D B s : ℕ}

def faceCore (a s : ℕ) (c : k) := X^s * (C c * (1+X)^(a-s))

lemma faceCore_expand (p a s : ℕ) (c : k) :
    expand k p (faceCore a s c) = facePiece p a s c := by
  rw [faceCore,facePiece,map_mul,map_mul,map_pow,map_pow,expand_X,expand_C,
    map_add,map_one,expand_X,← pow_mul]

lemma faceCore_degree (c : k) (hs : s ≤ a) : (faceCore a s c).natDegree ≤ a := by
  have hc : (1+X : Polynomial k).natDegree = 1 := by
    simpa only [C_1,add_comm] using natDegree_X_add_C (1 : k)
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  apply (Nat.add_le_add_left (natDegree_C_mul_le _ _) _).trans
  rw [natDegree_pow,hc,mul_one,Nat.add_sub_of_le hs]

lemma faceCore_cut (c : k) (ha : l ≤ a) (hs : s < B → s ≤ l) :
    X^B ∣ faceCore a s c - (1+X)^(a-l) *
      (if s ≤ l then faceCore l s c else 0) := by
  unfold faceCore
  split
  · next hle =>
    rw [show (a-s)=(a-l)+(l-s) by omega,pow_add]
    convert dvd_zero (X^B : Polynomial k) using 1
    ring
  · next hgt =>
    rw [mul_zero,sub_zero]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : B ≤ s)) _

variable [Fact p.Prime] [CharP k p] {N i : ℕ} {d : Exp} {I : Finset ℕ} {f : ℕ → MP k}

lemma Leading.derivative_gap (hl : Leading p N I f i d)
    (hdeg : (endPoly p N I f i d).natDegree ≤ i+p*b)
    (hD : d 0+D = a+b) (ha : a ≤ d 0)
    (hs : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ a)
    (hB : D+l+1 < B)
    (hg : ∀ u ∈ endFace p N I f i d, deltaFace d u < B → deltaFace d u ≤ l) :
    a%p ≤ l+D := by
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
    apply derivative_residue hle (fun hz => hQ (by rw [hz,map_zero])) (P := P) _ hB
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
