module

public import ForkPrice
import Mathlib.Tactic.LinearCombination

/-!
Sharp up to an additive constant. Over a trivial absolute value each
wire is locally recoverable from the fork by fixing one leg and
rescaling the row at zero. The opposite estimate uses one sum bound.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Cuts

open Real NumberField OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K : Type} [Field K] (P : PlanePrice (trivAV K)) (a b c : Plane)
  (n : ℕ) [NeZero n] {x y : K}

lemma wire_left_le (hx : x ≠ 0) (hz : x+y ≠ 0) :
    ↑(dist b c*log n) ≤ planar P a b c n (fork x y) := by
  let g (z : Fin n × Fin n) : K := (if z.1=0 then x+y else x)⁻¹
  have hp : (Layout.wire b c _).At b g := by
    intro z w h
    unfold g
    rw [h.1 rfl]
  have h := P.val_wire b c (Fin n)
  rw [Flat.Cap.width_pair,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  rw [← h,planar]
  apply P.val_le_of_pull_mul (f:=fun z => (0,z)) _ hp.pure (fun _ => trivAV_le_one _)
  · intro ⟨i,j⟩
    unfold wire
    by_cases h : i=j
    · subst j
      by_cases hi : i=0
      · simp [g,fork,hi,hz]
      · simp [g,fork,hi,hx]
    · by_cases hi : i=0
      · subst i; simp [fork,h]
      · simp [fork,h,hi]
  · exact fun _ _ _ h => ⟨fun _ => rfl,h⟩

lemma wire_right_le (hy : y ≠ 0) (hz : x+y ≠ 0) :
    ↑(dist c a*log n) ≤ planar P a b c n (fork x y) := by
  let g (z : Fin n × Fin n) : K := (if z.1=0 then x+y else y)⁻¹
  have hp : (Layout.wire a c _).At a g := by
    intro z w h
    unfold g
    rw [h.1 rfl]
  have h := P.val_wire a c (Fin n)
  rw [Flat.Cap.width_pair,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  rw [dist_comm c a,← h,planar]
  apply P.val_le_of_pull_mul (f:=fun z => (z.1,0,z.2)) _ hp.pure (fun _ => trivAV_le_one _)
  · intro ⟨i,j⟩
    unfold wire
    by_cases h : i=j
    · subst j
      by_cases hi : i=0
      · simp [g,fork,hi,hz]
      · simp [g,fork,hi,hy]
    · by_cases hi : i=0
      · subst i; simp [fork,h]
      · simp [fork,h,hi]
  · exact fun _ _ _ h => ⟨h.1,fun _ => rfl,h.2⟩

lemma fork_upper (hx : x ≠ 0) (hy : y ≠ 0) :
    planar P a b c n (fork x y) ≤
    ↑(max (dist b c) (dist c a) * log n + Flat.width {a,b,c} * log 2) := by
  have h₁ : (fork x 0 : Cube n → K) = x • fork 1 0 := by
    funext z
    by_cases h : z.1=0 ∧ z.2.1=z.2.2 <;> simp [fork,h]
  have h₂ : (fork 0 y : Cube n → K) = y • fork 0 1 := by
    funext z
    by_cases h : z.2.1=0 ∧ z.1=z.2.2 <;> simp [fork,h]
  rw [split,h₁,h₂,planar]
  refine (P.val_add_le (by simp : ({a,b,c}:Finset Plane).Nonempty)
    (triple_supp a b c n) _ _).trans ?_
  rw [P.val_smul,P.val_smul,trivAV_eq_one hx,trivAV_eq_one hy]
  have h := planar_left P a b c n
  have h' := planar_right P a b c n
  unfold planar at h h'
  rw [h,h',max_mul_of_nonneg _ _ (log_natCast_nonneg n)]
  simp [logBot]

theorem fork_band (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0) :
    let r := max (dist b c) (dist c a) * log n
    ↑r ≤ planar P a b c n (fork x y) ∧
    planar P a b c n (fork x y) ≤ ↑(r + Flat.width {a,b,c} * log 2) := by
  refine ⟨?_,fork_upper P a b c n hx hy⟩
  rw [max_mul_of_nonneg _ _ (log_natCast_nonneg n)]
  rcases le_total (dist b c*log n) (dist c a*log n) with h|h
  · rw [max_eq_right h]; exact wire_right_le P a b c n hy hz
  · rw [max_eq_left h]; exact wire_left_le P a b c n hx hz

#print axioms fork_band
end ABCHeight.Cuts
