import WittFlagGrid
import WittFlagSupport

/-! # Isolating a selected index on the leading face -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i : ℕ} {Q : MP k} {z d : Exp}

omit [Fact p.Prime] [CharP k p] in
lemma Leading.singleton {I : Finset ℕ} {f : ℕ → MP k}
    (hl : Leading p N I f i d) {u : EndTerm} (hu : u ∈ endFace p N I f i d) :
    Leading p N {u.1} f u.1 u.2 := by
  obtain ⟨⟨ha,hI⟩,ht⟩ := endFace_mem.mp hu
  refine ⟨⟨mem_singleton_self _,ha.2⟩,?_⟩
  intro r e he
  have hr := mem_singleton.mp he.1
  subst r
  have hs := hl.2 _ e ⟨ha.1,he.2⟩
  refine ⟨hs.1.trans_eq hI.symm,fun heq => ?_⟩
  have hs' := hs.2 (heq.trans hI)
  refine ⟨hs'.1.trans_eq ht.symm,fun hte => ⟨?_,le_rfl⟩⟩
  intro j hj
  exact ((hs'.2 (hte.trans ht)).1 j hj).trans
    ((((hl.2 _ _ ha).2 hI).2 ht).1 j hj).symm

end ABCHeight.WittArc
