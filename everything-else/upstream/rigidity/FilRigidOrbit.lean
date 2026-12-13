module

public import FilRigidForcing
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
A concrete transversal for the forced integer stabilizer.
The cardinality lower bound only requires the separated center
and the two designated translations.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform.Rigidity

abbrev Digits (s p : ℕ) := Fin p × ((i : Fin s) → Fin (p^(i.val+1)))

def values {s p : ℕ} (a : (i : Fin s) → Fin (p^(i.val+1))) : Vec s :=
  fun i => (a i).val

def word {s p : ℕ} (a : Digits s p) : Mask s :=
  B s a.1.val * vector (values a.2)

theorem digit_count (s p : ℕ) :
    Fintype.card (Digits s p) = p^(1+s*(s+1)/2) := by
  unfold Digits
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, pow_add, pow_one]
  have h : (∑ i : Fin s, (i.val+1)) = s*(s+1)/2 := by
    have H := Finset.sum_range_id (s+1)
    rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel, Nat.mul_comm (s+1)] at H
    rw [← Fin.sum_univ_eq_sum_range] at H
    exact H
  rw [h]

private theorem bounded {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hd : (n:ℤ) ∣ (b:ℤ)-a) : a = b := by
  have he : (a:ℤ)%n = (b:ℤ)%n := Int.modEq_iff_dvd.mpr hd
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb)] at he
  exact_mod_cast he

variable {s p : ℕ} [NeZero s] {H : Subgroup (Mask s)}

theorem transversal (hs : 2 ≤ s) (hp : p.Prime)
    (ha : A s p ∈ H) (hb : B s p ∈ H) (hn : center s ((p:ℤ)^(s-1)) ∉ H)
    {a b : Digits s p} (he : (word a)⁻¹ * word b ∈ H) : a = b := by
  have hd : ∀ z, center s z ∈ H → (p:ℤ)^s ∣ z := fun _ h => center_div hp ha hb hn h
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  have hz : (p:ℤ) ∣ (j.val:ℤ)-i.val := by
    have h := scalar_div hs hp ha hd he
    simpa only [word, B,vector,z_mul,z_inv,add_zero,sub_eq_neg_add] using h
  have hij := Fin.ext (bounded i.isLt j.isLt hz)
  subst j
  have hv : vector (values v - values u) ∈ H := by
    change (B s i.val * vector (values u))⁻¹ * (B s i.val * vector (values v)) ∈ H at he
    rw [mul_inv_rev, mul_assoc,inv_mul_cancel_left] at he
    rwa [sub_eq_neg_add,vector_add,vector_neg]
  have hlow (n : ℕ) (hn : n ≤ s) : Low n (values v - values u) := by
    induction n with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      have h := ih (by omega)
      intro k hk
      by_cases e : k.val = n
      · have hl : Lead n ((v k).val - ((u k).val:ℤ)) (values v - values u) := by
          refine ⟨h,?_⟩
          intro r hr
          rw [show r = k from Fin.ext (hr.trans e.symm)]
          rfl
        have d := leading_div hp hb hd hv hl hn
        rw [← e,← Nat.cast_pow] at d
        have eq := bounded (u k).isLt (v k).isLt d
        simp [values,eq]
      · exact h k (by omega)
  have heq := sub_eq_zero.mp (hlow s le_rfl).done
  have eq : u=v := by
    funext j
    apply Fin.ext
    have t : ((v j).val:ℤ) = ((u j).val:ℤ) := congrFun heq j
    exact_mod_cast t.symm
  rw [eq]

theorem orbit_bound {X : Type} [Fintype X] (hs : 2 ≤ s) (hp : p.Prime)
    (ha : A s p ∈ H) (hb : B s p ∈ H) (hn : center s ((p:ℤ)^(s-1)) ∉ H)
    (F : Mask s → X) (hF : ∀ g h, F g = F h → g⁻¹*h ∈ H) :
    p^(1+s*(s+1)/2) ≤ Fintype.card X := by
  rw [← digit_count]
  exact Fintype.card_le_of_injective (fun a : Digits s p => F (word a))
    (fun _ _ h => transversal hs hp ha hb hn (hF _ _ h))

#print axioms orbit_bound

end ABCHeight.Filiform.Rigidity
