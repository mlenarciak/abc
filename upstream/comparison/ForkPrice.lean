module

public import ForkPlane
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-!
A plane price has the four normalizations in the menu obstruction. They
are direct consequences of the direct-sum law, for any absolute value.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Cuts

open Real NumberField OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (P : PlanePrice v)
    (a b c : Plane) (n : ℕ)

def planar : Rule K := fun n T => P.val (Layout.triple a b c (Fin n)) T

lemma triple_supp :
    (Layout.triple a b c (Fin n)).supp ⊆ ({a,b,c}:Finset Plane) := by
  apply (Layout.supp_prod _ _).trans
  apply Set.union_subset
  · exact (Layout.supp_atom _ _).trans (by simp)
  · apply (Layout.supp_prod _ _).trans
    exact Set.union_subset ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp))

lemma turn_planar : turn (planar P a b c) = planar P b c a := by
  funext n T
  let e : Cube n ≃ Cube n :=
    ⟨rot,fun z => (z.2.2,z.1,z.2.1),fun _ => rfl,fun _ => rfl⟩
  apply P.val_equiv e
  · exact fun _ _ _ h => ⟨h.2.1,h.2.2,h.1⟩
  · exact fun _ => rfl

variable [NeZero n]

lemma planar_ghz : planar P a b c n ghz = ↑(Flat.width {a,b,c}*log n) := by
  have hd : (ghz : Cube n → K) = ∑ i : Fin n,
      fun z => if z = (i,i,i) then 1 else 0 := by
    funext ⟨x,y,z⟩
    rw [Finset.sum_apply,Finset.sum_eq_single x]
    · simp [ghz,eq_comm (a:=x)]
      grind
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [planar,hd,P.val_label_soft (by simp : ({a,b,c}:Finset Plane).Nonempty)
    (triple_supp a b c n),soft_const,zero_add,Fintype.card_fin]
  intro s hs i j h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  exact hs.elim h.1 (fun h' => h'.elim h.2.1 h.2.2)

lemma planar_left : planar P a b c n (fork 1 0) = ↑(dist b c*log n) := by
  have he : (fork 1 0 : Cube n → K) =
      tmul (fun i => if i = (0:Fin n) then 1 else 0) (wire (Fin n) K) := by
    funext ⟨x,y,z⟩
    by_cases h : x=0 <;> simp [tmul,wire,fork,h]
  rw [planar,he,P.val_tmul,P.val_delta,zero_add,P.val_wire,Flat.Cap.width_pair,
    Nat.card_eq_fintype_card,Fintype.card_fin]

lemma planar_right : planar P a b c n (fork 0 1) = ↑(dist c a*log n) := by
  rw [← turn_left (P:=planar P a b c),turn_planar,planar_left]

lemma planar_third : planar P a b c n third = ↑(dist a b*log n) := by
  rw [← turn_right (P:=planar P a b c),turn_planar,planar_right]

theorem no_planar_rank_menu [NumberField K] {C : ℝ} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (hr : RankOnly (planar P a b c)) :
    ¬ CubeMenu (planar P a b c) C :=
  no_plane_menu hab hbc hca hr (by intro i _; simp [planar]) (fun i _ => planar_left P a b c i)
    (fun i _ => planar_right P a b c i) (fun i _ => planar_third P a b c i)
    (fun i _ => planar_ghz P a b c i)

#print axioms no_planar_rank_menu
end ABCHeight.Cuts
