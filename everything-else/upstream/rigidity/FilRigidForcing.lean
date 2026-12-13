module

public import FilRigidCore
import Mathlib.Tactic

/-!
The center separation axiom fixes the entire stabilizer, not only
its cardinality. A triangular reduction suffices.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform.Rigidity

variable {s n p : ℕ} [NeZero s] {H : Subgroup (Mask s)}
  {g : Mask s} {v : Vec s} {x : ℤ}

theorem lift_coefficient (s p : ℕ) [NeZero s] {x : ℤ} {j : ℕ}
    (hd : (p:ℤ)^(j+1) ∣ x) :
    ∃ w, vector w ∈ core s p ∧ Lead j x w := by
  obtain ⟨k,rfl⟩ := hd
  have ha := multiple (A s) A_add (first_core s p) k
  obtain ⟨w, hw, hlead⟩ := iterate_mem (second_core s p) (v:=spike 0 ((p:ℤ)*k)) ha Lead.first j
  change Lead (0+j) ((p:ℤ)^j*((p:ℤ)*k)) w at hlead
  rw [zero_add,← mul_assoc,← pow_succ] at hlead
  exact ⟨w, hw, hlead⟩

private theorem peel (hp : p.Prime) (ha : A s p ∈ H) (hb : B s p ∈ H)
    (hd : ∀ z, center s z ∈ H → (p:ℤ)^s ∣ z) (hv : vector v ∈ H) :
    vector v ∈ core s p := by
  have aux (n : ℕ) (hn : n ≤ s) :
      ∃ w : Vec s, Low n w ∧ vector w ∈ H ∧ vector (v - w) ∈ core s p := by
    induction n with
    | zero =>
      exact ⟨v,fun _ h => False.elim (Nat.not_lt_zero _ h),hv,by
        rw [sub_self,vector_zero]
        exact (core s p).one_mem⟩
    | succ n ih =>
      obtain ⟨w, hw, hw', hw''⟩ := ih (by omega)
      let j : Fin s := ⟨n,hn⟩
      have lead : Lead n (w j) w := ⟨hw,fun k hk => congrArg w (Fin.ext hk)⟩
      have dvd := leading_div hp hb hd hw' lead hn
      obtain ⟨r, hr, hr'⟩ := lift_coefficient s p dvd
      refine ⟨w-r,lead.sub hr',?_,?_⟩
      · rw [sub_eq_add_neg,vector_add,vector_neg]
        exact H.mul_mem hw' (H.inv_mem (core_le ha hb hr))
      · rw [show v-(w-r) = (v-w)+r by abel,vector_add]
        exact (core s p).mul_mem hw'' hr
  obtain ⟨w, hw, _, hz⟩ := aux s le_rfl
  rwa [hw.done,sub_zero] at hz

theorem forced (hs : 2 ≤ s) (hp : p.Prime)
    (ha : A s p ∈ H) (hb : B s p ∈ H) (hn : center s ((p:ℤ)^(s-1)) ∉ H) :
    H = core s p := by
  refine le_antisymm ?_ (core_le ha hb)
  intro g hg
  have hd : ∀ z, center s z ∈ H → (p:ℤ)^s ∣ z := fun _ h => center_div hp ha hb hn h
  obtain ⟨k,hk⟩ := scalar_div hs hp ha hd hg
  have hB : B s g.z ∈ core s p := hk.symm ▸ multiple (B s) B_add (second_core s p) k
  have hv : vector g.col ∈ H := by
    have := H.mul_mem hg (H.inv_mem (core_le ha hb hB))
    have he : g * (B s g.z)⁻¹ = vector g.col := by
      exact eq_mul_inv_iff_mul_eq.mpr (factor g).symm |>.symm
    rwa [he] at this
  have hA := peel hp ha hb hd hv
  exact (factor g).symm ▸ (core s p).mul_mem hA hB

#print axioms forced

end ABCHeight.Filiform.Rigidity
