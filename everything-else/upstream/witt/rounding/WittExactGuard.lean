import WittExactGap

/-!
# An endpoint residue cannot exceed the excess on both sides
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i x y e : ℕ} {Q : MP k} {z d : Exp}

lemma residue_rewrite {t r k a x : ℕ} (hk : r ∣ k) :
    (k+t+x+a)%r = (x+t%r+a%r)%r := by
  obtain ⟨q,rfl⟩ := hk
  rw [← Nat.mod_add_div t r,← Nat.mod_add_div a r]
  rw [show r*q+(t%r+r*(t/r))+x+(a%r+r*(a/r)) =
    (x+t%r+a%r)+r*(q+t/r+a/r) by ring, Nat.add_mul_mod_self_left,
    Nat.mod_add_div,Nat.mod_add_div]

lemma Flag.exact_guard (F : Flag p h n m Q z N i d) (he : e+1 ≤ h)
    (gap : StretchGapAt k p h Q z N) (room : e+1 ≤ p^(h-(e+1)))
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hD : Index p i d = (h+1)*(p^h*z h)+p*y)
    {a b D : ℕ} (hn : n = i+p*a) (hm : m = i+p*b) (hab : d 0+D = a+b)
    (hsmall : x+y+D < p^e-1) :
    (x+tailWt p d%p^e+a%p^e)%p^e ≤ x+y+D ∨
    (x+tailWt p d%p^e+b%p^e)%p^e ≤ x+y+D := by
  let U := tailWt p d%p^e
  let l := y-(x+U)
  obtain ⟨hy,hgap⟩ := F.cut_gap he gap room hi hD (by omega)
  have heq : x+U+l = y := by unfold l U; omega
  by_cases ha : a ≤ d 0
  · left
    by_cases hw : x+U+a%p^e < p^e
    · apply (Nat.mod_le ..).trans
      by_cases hlt : l ≤ a%p^e
      · have hdeg := F.lead.endPoly_upper F.other F.endSize
        rw [hm] at hdeg
        have h := F.lead.short_gap_at_residue hdeg hab hlt ha
        suffices a%p^e ≤ l+D by unfold U at *; omega
        apply h
        · intro u hu
          have hle := F.small u.1 (endFace_mem.mp hu).1.1.1
          rw [(F.lead.face_index hu).1,hn] at hle
          exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle)
            (Fact.out : p.Prime).pos
        · intro u hu hs
          have hb := hgap u hu (by unfold U at *; omega)
          unfold U at *
          omega
      · unfold U at *
        omega
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt hw)]
      apply (Nat.mod_le ..).trans
      have := Nat.mod_lt a (pow_pos (Fact.out : p.Prime).pos e)
      omega
  · right
    apply (Nat.mod_le ..).trans
    have := Nat.mod_le b (p^e)
    omega

end ABCHeight.WittArc
