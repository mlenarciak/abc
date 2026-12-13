module
public import MixedWitt

/-! The common row budget for the triangular Witt distribution system. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed
open Filter OAI.NumberTheory.ABC.Polar

theorem shared_input : Shared.SharedInput := by
  intro I J _ _ _ _ A s q _ hA hs hq
  filter_upwards [linear_large hA hs hq] with p hp
  intro hi
  let D := budget s p q (Fintype.card I)
  have he (a : J × Fin s) := image_isWeightedHomogeneous (p := p) A a
  have hL (a : J × Fin s) :
      MvPolynomial.IsWeightedHomogeneous (energy p)
        (Row.forms A a : Poly _ (ZMod p)) (energy p a) :=
    weight_forms _ A (fun h => h.val * p ^ h.val) a
  have hw (a : J × Fin s) : 0 < genWeight p a := pow_pos hi.out.pos _
  have hx := perturb (admissible_lower s p q) he hL (witt_low A)
    (s * D) (global_energy p D) hp
  obtain ⟨r,hr⟩ := retract (admissible_zero s p q) hw he hx
    (genCap p q) (unsafe_cap hs hq hi.out.pos)
  refine ⟨r, ?_⟩
  intro i g hg
  apply hr g
  intro m hm ha
  exact (hg m hm).not_ge (channel_bound i hs hq hi.out.pos ha).le

theorem shared_polar : Shared.SharedPolar := Shared.polar_of_shared shared_input

#print axioms shared_input
#print axioms shared_polar
end ABCHeight.Mixed
