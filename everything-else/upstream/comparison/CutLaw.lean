module

/- Rank profiles of nonzero tensors on a fixed set of parties.
   All coordinates and all prices below are logarithmic in base two.
   Only the operations used in the proof are required.
   No arithmetic tensor comparison theorem enters this module. -/

public import CutIncidence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ABCHeight.CutPrice

open Finset

@[expose] public section

/-- Abstract hypotheses on a collection of logarithmic flattening
profiles. The extra anchor is always included in a shared label.
The real q can be one bit or the log-rank of any of the given tensors. -/
structure Law (α T : Type) [Fintype α] [DecidableEq α] where
  rank : T → Cut α → ℝ
  price : T → ℝ
  rate : Finset α → ℝ
  normalized : rate univ = 1
  rank_only : ∀ X Y, rank X = rank Y → price X = price Y
  unit : ∃ X, rank X = 0 ∧ price X = 0
  product : ∀ X Y, ∃ Z, rank Z = rank X + rank Y ∧ price Z = price X + price Y
  share : ∀ (S : Finset α) (q : ℝ), (q = 1 ∨ ∃ X B, q = rank X B) →
    ∃ Z, (∀ B, rank Z B = q*crosses S B) ∧ price Z = q*rate S

variable {α T : Type} [Fintype α] [DecidableEq α]

namespace Law

variable (P : Law α T)

/-- A profile delta between two tensors, with a price delta. -/
def Delta (x : Cut α → ℝ) (u : ℝ) : Prop :=
  ∃ X Y, (∀ i, P.rank X i - P.rank Y i = x i) ∧ P.price X - P.price Y = u

/-- A direct sum supplies this bounded simultaneous approximation to a
coordinatewise maximum. The price bound uses only monotonicity and a
dimension-independent cost for adding two tensors. -/
def BoundedJoin : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y, ∃ Z,
    (∀ i, |P.rank Z i - max (P.rank X i) (P.rank Y i)| ≤ C) ∧
    |P.price Z - max (P.price X) (P.price Y)| ≤ C

/-- Explicit weight of a cut in terms of calibrated shared labels. -/
noncomputable def weight (A : Cut α) : ℝ :=
  ∑ S ∈ A.val.powerset, (-1:ℝ)^(S.card+1)*P.rate (A.valᶜ ∪ S)

theorem Delta.origin {P : Law α T} : P.Delta 0 0 := by
  obtain ⟨X,-⟩ := P.unit
  exact ⟨X,X,fun _ => sub_self _,sub_self _⟩

theorem Delta.add {P : Law α T} {x y : Cut α → ℝ} {a b : ℝ}
    (h : P.Delta x a) (g : P.Delta y b) : P.Delta (x+y) (a+b) := by
  obtain ⟨X,Y,hr,hp⟩ := h
  obtain ⟨U,V,gr,gp⟩ := g
  obtain ⟨A,ha,pa⟩ := P.product X U
  obtain ⟨B,hb,pb⟩ := P.product Y V
  refine ⟨A,B,fun i => ?_,?_⟩
  · rw [ha,hb,Pi.add_apply,Pi.add_apply,Pi.add_apply,← hr i,← gr i]
    ring
  · rw [pa,pb,← hp,← gp]
    ring

theorem Delta.neg {P : Law α T} {x : Cut α → ℝ} {a : ℝ}
    (h : P.Delta x a) : P.Delta (-x) (-a) := by
  obtain ⟨X,Y,hr,hp⟩ := h
  exact ⟨Y,X,fun i => by rw [Pi.neg_apply,← hr i,neg_sub],by rw [← hp,neg_sub]⟩

theorem Delta.sign {P : Law α T} {x : Cut α → ℝ} {a : ℝ}
    (h : P.Delta x a) (n : ℕ) :
    P.Delta (fun i => (-1:ℝ)^n*x i) ((-1:ℝ)^n*a) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simpa [pow_succ,Pi.neg_def] using ih.neg

theorem Delta.scale {P : Law α T} {x : Cut α → ℝ} {a : ℝ}
    (h : P.Delta x a) (n : ℕ) : P.Delta (fun i => n*x i) (n*a) := by
  induction n with
  | zero => simpa [Pi.zero_def] using (Delta.origin (P:=P))
  | succ n ih =>
    simpa [add_mul,Pi.add_def] using ih.add h

theorem delta_sum {ι : Type} (s : Finset ι) (x : ι → Cut α → ℝ)
    (a : ι → ℝ) (h : ∀ j, P.Delta (x j) (a j)) :
    P.Delta (fun i => ∑ j ∈ s, x j i) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (Delta.origin (P:=P))
  | @insert j s hj ih => simpa [sum_insert hj,Pi.add_def] using (h j).add ih

theorem axis (A : Cut α) (q : ℝ) (hq : q = 1 ∨ ∃ X B, q = P.rank X B) :
    P.Delta (fun B => if A = B then q else 0) (P.weight A*q) := by
  let f (S : Finset α) := A.valᶜ ∪ S
  have one (S : Finset α) : P.Delta (fun i => q*crosses (f S) i) (q*P.rate (f S)) := by
    obtain ⟨X,hx,hp⟩ := P.share (f S) q hq
    obtain ⟨Y,hy,hy'⟩ := P.unit
    exact ⟨X,Y,fun i => by simp [hx,hy], by simp [hy', hp]⟩
  have h := P.delta_sum A.val.powerset
    (fun S i => (-1:ℝ)^(S.card+1)*(q*crosses (f S) i))
    (fun S => (-1:ℝ)^(S.card+1)*(q*P.rate (f S))) (fun S => (one S).sign _)
  have he (B : Cut α) : ∑ S ∈ A.val.powerset, (-1:ℝ)^(S.card+1)*(q*crosses (f S) B)
        = if A = B then q else 0 := by
    simp_rw [mul_left_comm _ q,← mul_sum,f,incidence]
    split <;> simp
  simp_rw [he] at h
  unfold weight
  rw [sum_mul]
  simp_rw [mul_assoc, mul_comm (P.rate _)]
  exact h

/-- Tensor products, the shared-label calibration and dependence on the
flattening ranks already force a fixed linear combination of log ranks. -/
theorem linear_price (X : T) : P.price X = ∑ A, P.weight A*P.rank X A := by
  have h := P.delta_sum univ
    (fun A B => if A = B then P.rank X A else 0)
    (fun A => P.weight A*P.rank X A) (fun A => P.axis A _ (Or.inr ⟨X,A,rfl⟩))
  obtain ⟨Y,Z,hYZ,vYZ⟩ := h
  obtain ⟨W,hw,pw⟩ := P.product X Z
  have e : P.rank Y = P.rank W := by
    rw [hw]
    funext i
    rw [Pi.add_apply,← sub_eq_iff_eq_add]
    simpa using hYZ i
  rw [P.rank_only Y W e,pw,add_sub_cancel_right] at vYZ
  exact vYZ

theorem total : ∑ A, P.weight A = 1 := by
  obtain ⟨X,hx,hp⟩ := P.share univ 1 (Or.inl rfl)
  have allCross (A : Cut α) : crosses univ A = 1 := by
    have nd : ¬ Disjoint univ A.val := by
      obtain ⟨i,hi⟩ := A.property
      exact fun h => disjoint_left.mp h (mem_univ i) hi
    simp [crosses,nd]
  simpa [hp,P.normalized,hx,allCross] using (P.linear_price X).symm

end Law

#print axioms Law.linear_price

end

end ABCHeight.CutPrice
