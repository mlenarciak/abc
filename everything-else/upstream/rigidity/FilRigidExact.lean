module

public import FilRigidOrbit
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
The orbit has exactly p^(1+s(s+1)/2) points even when the carrier
of the action is infinite. We construct both directions of the
equivalence between the orbit and a product of digit sets.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform.Rigidity

variable {s p : ℕ} [NeZero s]

private theorem choose_digits (hp : p.Prime) (v : Vec s) :
    ∃ a : (i : Fin s) → Fin (p^(i.val+1)),
      vector (v - values a) ∈ core s p := by
  have aux (n : ℕ) (hn : n ≤ s) :
      ∃ w : Vec s, vector (v-w) ∈ core s p ∧
        ∀ i : Fin s, i.val < n → 0 ≤ w i ∧ w i < (p:ℤ)^(i.val+1) := by
    induction n with
    | zero =>
      refine ⟨v,?_,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      rw [sub_self,vector_zero]
      exact (core s p).one_mem
    | succ n ih =>
      obtain ⟨w, hw, hw'⟩ := ih (by omega)
      let j : Fin s := ⟨n,hn⟩
      let k : ℤ := (p:ℤ)^(n+1)
      have hk : 0 < k := pow_pos (by exact_mod_cast hp.pos) _
      obtain ⟨r, hr, hl⟩ := lift_coefficient s p (j:=n)
        (x:=k*(w j/k)) (dvd_mul_right ..)
      refine ⟨w-r,?_,?_⟩
      · rw [show v-(w-r) = (v-w)+r by abel,vector_add]
        exact (core s p).mul_mem hw hr
      · intro i hi
        by_cases e : i.val = n
        · rw [show i=j from Fin.ext e,Pi.sub_apply,hl.val j rfl]
          change 0 ≤ w j-k*(w j/k) ∧ w j-k*(w j/k) < k
          rw [← Int.emod_def]
          exact ⟨Int.emod_nonneg _ hk.ne',Int.emod_lt_of_pos _ hk⟩
        · have e' : i.val < n := by omega
          rw [Pi.sub_apply,hl.low i e', sub_zero]
          exact hw' i e'
  obtain ⟨w, hw, hw'⟩ := aux s le_rfl
  have h (i : Fin s) : (w i).toNat < p^(i.val+1) := by
    have := hw' i i.isLt
    have he : ((w i).toNat:ℤ) < (p:ℤ)^(i.val+1) := by
      rw [Int.toNat_of_nonneg this.1];exact this.2
    exact_mod_cast he
  let a : (i : Fin s) → Fin (p^(i.val+1)) := fun i => ⟨_,h i⟩
  have ha : values a = w := by
    funext i
    exact Int.toNat_of_nonneg (hw' i i.isLt).1
  exact ⟨a,by rwa [ha]⟩

theorem cover (hp : p.Prime) (g : Mask s) :
    ∃ a : Digits s p, (word a)⁻¹ * g ∈ core s p := by
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have h₀ := Int.emod_nonneg g.z hp'.ne'
  let i : Fin p := ⟨(g.z % (p:ℤ)).toNat, by
    have h : (((g.z % (p:ℤ)).toNat:ℤ)) < p := by
      rw [Int.toNat_of_nonneg h₀]
      exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h⟩
  let u := (B s i.val)⁻¹ * g
  have hu : u.z = (p:ℤ)*(g.z/p) := by
    have ei : (i.val:ℤ) = g.z % (p:ℤ) := Int.toNat_of_nonneg h₀
    change -(i.val:ℤ)+g.z = _
    rw [ei,Int.emod_def]
    abel
  have hu' : B s u.z ∈ core s p := by
    rw [hu]
    exact multiple (B s) B_add (second_core s p) _
  obtain ⟨a,ha⟩ := choose_digits hp u.col
  refine ⟨⟨i,a⟩,?_⟩
  change (B s i.val * vector (values a))⁻¹ * g ∈ _
  rw [mul_inv_rev, mul_assoc]
  change (vector (values a))⁻¹ * u ∈ _
  rw [factor u, ← mul_assoc, ← vector_neg, ← vector_add, ← sub_eq_neg_add]
  exact (core s p).mul_mem ha hu'

theorem orbit_exact {X : Type*} [MulAction (Mask s) X] (o : X) (hs : 2 ≤ s)
    (hp : p.Prime) (ha : A s p • o = o) (hb : B s p • o = o)
    (hn : center s ((p:ℤ)^(s-1)) • o ≠ o) :
    MulAction.stabilizer (Mask s) o = core s p ∧
    Nat.card (MulAction.orbit (Mask s) o) = p^(1+s*(s+1)/2) := by
  let H := MulAction.stabilizer (Mask s) o
  have hH : H = core s p := forced hs hp ha hb hn
  have he (g h : Mask s) : g⁻¹*h ∈ H ↔ g • o = h • o := by
    rw [show H = MulAction.stabilizer (Mask s) o from rfl, MulAction.mem_stabilizer_iff,
      mul_smul, inv_smul_eq_iff, eq_comm]
  let F : Digits s p → MulAction.orbit (Mask s) o :=
    fun a => ⟨word a • o, word a,rfl⟩
  have inj : Function.Injective F := by
    intro a b hab
    exact transversal (H:=H) hs hp ha hb hn ((he _ _).mpr (congrArg Subtype.val hab))
  have sur : Function.Surjective F := by
    rintro ⟨x,g,rfl⟩
    obtain ⟨a, h⟩ := cover hp g
    rw [← hH] at h
    exact ⟨a,Subtype.ext ((he _ _).mp h)⟩
  refine ⟨hH,?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨inj,sur⟩),Nat.card_eq_fintype_card,digit_count]

#print axioms orbit_exact

end ABCHeight.Filiform.Rigidity
