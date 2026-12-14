import WittExactDigits
import WittExactFace

/-!
# The shifted face is empty throughout the required residue interval
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i x y e : ℕ} {Q : MP k} {z d : Exp}

lemma Flag.cut_gap (F : Flag p h n m Q z N i d) (he : e+1 ≤ h)
    (gap : StretchGapAt k p h Q z N) (room : e+1 ≤ p^(h-(e+1)))
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hD : Index p i d = (h+1)*(p^h*z h)+p*y)
    (hsmall : x+y < p^e) :
    x+tailWt p d%p^e ≤ y ∧
    ∀ u ∈ endFace p N (residueIndex p Q z) (chart p h Q) i d,
      x+tailWt p d%p^e+deltaFace d u < p^e →
        x+tailWt p d%p^e+deltaFace d u ≤ y := by
  let S := endFace p N (residueIndex p Q z) (chart p h Q) i d
  let T := tailWt p d
  have hp := (Fact.out : p.Prime)
  have short (u : EndTerm) (hu : u ∈ S) (b : ℕ) (hb : ¬ p ∣ T.choose b)
      (hs : x+deltaFace d u+b < p^e) : x+deltaFace d u+b ≤ y := by
    obtain ⟨v,hv,hw⟩ := gap F (by omega) hi hD u hu b hb
    refine stair_at_cut hp.pos he room ?_ hv hw
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hs hp.pos
  have h0 : (⟨i,d⟩ : EndTerm) ∈ S := endFace_mem.mpr ⟨⟨F.lead.1,rfl⟩,rfl⟩
  have first (b : ℕ) (hb : ¬ p ∣ T.choose b) (hs : x+b < p^e) : x+b ≤ y := by
    have := short _ h0 b hb
    simp only [deltaFace,Nat.sub_self,add_zero] at this
    exact this hs
  obtain ⟨hu,hy⟩ := reach_binomial_halfway (p := p) (T := T) e
    (P := fun a => x+a ≤ y)
    (first 0 (by rw [Nat.choose_zero_right]; exact hp.not_dvd_one) (by omega))
    (fun a b _ hstep hb ha => first b hb (by omega))
  refine ⟨hy, ?_⟩
  intro u hmem hlt
  rw [add_right_comm] at hlt ⊢
  exact short u hmem _ hu hlt

end ABCHeight.WittArc
