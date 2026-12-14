import WittFiveFace
import WittFiveCapacity
import WittExactGuard

/-! # Individual degree residues when the capacity is too small -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i x y e : ℕ} {Q : MP k} {z d : Exp}

lemma Flag.hasse_guard (F : Flag p h n m Q z N i d) (hh : 0 < h)
    (gap : StretchGapAt k p h Q z N)
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hD : Index p i d = (h+1)*(p^h*z h)+p*y)
    {a b D : ℕ} (hn : n = i+p*a) (hm : m = i+p*b) (hab : d 0+D = a+b)
    (hsmall : lowerCapacity p h (p*(x+y+D+p^e)) < p^h+p*y) :
    (x+tailWt p d%p^(e+1)+a%p^(e+1))%p^(e+1) ≤ x+y+D ∨
    (x+tailWt p d%p^(e+1)+b%p^(e+1))%p^(e+1) ≤ x+y+D := by
  let U := tailWt p d%p^(e+1)
  let l := y-(x+U)
  obtain ⟨hy,hgap⟩ := F.hasse_cut_gap hh gap hi hD hsmall
  have heq : x+U+l = y := by unfold l U; omega
  by_cases ha : a ≤ d 0
  · left
    apply (Nat.mod_le ..).trans
    have hdeg := F.lead.endPoly_upper F.other F.endSize
    rw [hm] at hdeg
    suffices a%p^(e+1) ≤ l+D by unfold U at *; omega
    refine F.lead.hasse_gap hdeg hab ha ?_ (B := D+l+p^e+1) (by omega) ?_
    · intro u hu
      have hle := F.small u.1 (endFace_mem.mp hu).1.1.1
      rw [(F.lead.face_index hu).1,hn] at hle
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle)
        (Fact.out : p.Prime).pos
    · intro u hu hs
      have hb := hgap u hu (by unfold U at *; omega)
      unfold U at *
      omega
  · right
    apply (Nat.mod_le ..).trans
    have := Nat.mod_le b (p^(e+1))
    omega

lemma hasse_complement {a b r E J : ℕ} (hr : 0 < r)
    (ht : a+b = r*J+E) (hb : b%r ≤ E) : a%r ≤ E := by
  have ha := Nat.mod_add_div a r
  have hc := Nat.mod_add_div b r
  have hn := Nat.mod_lt a hr
  by_cases h : J ≤ a/r + b/r
  · have := Nat.mul_le_mul_left r h
    rw [mul_add] at this
    omega
  · have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt (by omega : a/r+b/r < J))
    rw [Nat.mul_succ,mul_add] at this
    omega

end ABCHeight.WittArc
