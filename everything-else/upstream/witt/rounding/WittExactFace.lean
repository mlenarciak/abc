import WittExactModulus

/-!
# Truncating a face at the relevant residue
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {a b l D s : ℕ}

omit [Fact p.Prime] in
lemma facePiece_truncate_at_residue {e : ℕ} (c : k) (ha : l ≤ a) (hs : s ≤ a%p^e → s ≤ l) :
    X^(p*(a%p^e+1)) ∣ facePiece p a s c - (1+X^p)^(a-l) *
      (if s ≤ l then facePiece p l s c else 0) := by
  split
  · next hle => rw [facePiece_rescale c hle ha,sub_self]; exact dvd_zero _
  · next hgt =>
    rw [mul_zero,sub_zero]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.mul_le_mul_left p
      (Nat.succ_le_of_lt (lt_of_not_ge (fun h => hgt (hs h)))))) _

variable {N i : ℕ} {d : Exp} {I : Finset ℕ} {f : ℕ → MP k} [CharP k p]

lemma Leading.short_gap_at_residue {e : ℕ} (hl : Leading p N I f i d)
    (hdeg : (endPoly p N I f i d).natDegree ≤ i+p*b)
    (hD : d 0+D = a+b) (hlow : l ≤ a%p^e) (ha : a ≤ d 0)
    (hs : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ a)
    (hg : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ a%p^e → deltaFace d u ≤ l) :
    a%p^e ≤ l+D := by
  let S := endFace p N I f i d
  let W (b : ℕ) (u : EndTerm) := facePiece p b (deltaFace d u) ((f u.1).coeff u.2)
  let Q := ∑ u ∈ S, W a u
  let P := ∑ u ∈ S, if deltaFace d u ≤ l then W l u else 0
  have he : endPoly p N I f i d = X^i * (1+X^p)^(d 0-a) * Q := hl.sumPieces ha hs
  have hn := hl.endPoly_ne
  rw [he] at hn hdeg
  have hQ := (mul_ne_zero_iff.mp hn).2
  rw [natDegree_mul (mul_ne_zero_iff.mp hn).1 hQ,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (unit_nonzero _),natDegree_X_pow,unit_degree] at hdeg
  have hb : b = (d 0-a)+D := by omega
  rw [hb,mul_add] at hdeg
  refine low_congruence_at_residue (P := P) (Q := Q) (by omega) hQ ?_ hlow ?_
  · apply natDegree_sum_le_of_forall_le
    intro u _
    split
    · next hu => exact facePiece_degree _ hu
    · simp
  · unfold P Q
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro u hu
    exact facePiece_truncate_at_residue _ (hlow.trans (Nat.mod_le ..)) (hg u hu)

end ABCHeight.WittArc
