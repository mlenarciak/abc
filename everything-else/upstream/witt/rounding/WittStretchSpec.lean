import WittFaceCut

/-! # The plane support reached after a constant multiplier -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial Filter

def StretchGapAt (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : ℕ) (Q : MP k) (z : Exp) (N : ℕ) : Prop :=
  ∀ {n m i x y : ℕ} {d : Exp}, Flag p h n m Q z N i d → 0 < h →
    i = p^h*z h+p*tailWt p d+p*x →
    Index p i d = (h+1)*(p^h*z h)+p*y →
    ∀ u ∈ endFace p N (residueIndex p Q z) (chart p h Q) i d,
      ∀ b : ℕ, ¬ p ∣ (tailWt p d).choose b →
        ∃ e : Exp, wt p e = p^h*z h + p*(x+deltaFace d u+b) ∧
          stairWt p h e + p*y = (h+1)*(p*(x+deltaFace d u+b))

end ABCHeight.WittArc
