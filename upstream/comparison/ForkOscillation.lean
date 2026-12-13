module

public import ForkBand
import Mathlib.Tactic.LinearCombination

/-! The price oscillation on full multilinear rank diverges in every shape n³. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Cuts

open Real NumberField OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K : Type} [Field K] {n : ℕ} {D : ℝ} {a b c : Plane}

def Spread (Q : Rule K) (n : ℕ) (D : ℝ) : Prop :=
  ∃ T : Cube n → K, profile T = (n,n,n) ∧ Q n T + ↑D < Q n ghz

lemma Spread.turn {Q : Rule K} (h : Spread (Cuts.turn Q) n D) : Spread Q n D := by
  obtain ⟨T,ht,he⟩ := h
  rw [turn_ghz] at he
  exact ⟨T ∘ rot,by rw [profile_rot,ht],he⟩

variable (P : PlanePrice (trivAV K)) [NeZero (2:K)]

theorem spread_of_gap [NeZero n]
    (h : D + Flat.width {a,b,c} * log 2 <
      (Flat.width {a,b,c} - max (dist b c) (dist c a)) * log n) :
    Spread (planar P a b c) n D := by
  have he : (1:K)+1 ≠ 0 := by rw [one_add_one_eq_two]; exact NeZero.ne _
  refine ⟨fork 1 1,profile_both one_ne_zero one_ne_zero he,?_⟩
  rw [planar_ghz]
  refine lt_of_le_of_lt (add_le_add_left (fork_upper P a b c n one_ne_zero one_ne_zero) _) ?_
  rw [← WithBot.coe_add,WithBot.coe_lt_coe]
  linarith only [h]

private lemma spread_eventually_ordered
    (hw : max (dist b c) (dist c a) < Flat.width {a,b,c}) (D : ℝ) :
    ∃ r : ℕ, ∀ n ≥ r, Spread (planar P a b c) n D := by
  let w := Flat.width {a,b,c}
  let m := max (dist b c) (dist c a)
  obtain ⟨r,hr⟩ := exists_nat_gt (exp ((D+w*log 2)/(w-m)))
  refine ⟨r,fun i hi => ?_⟩
  have h := hr.trans_le (Nat.cast_le.mpr hi)
  have he : 0 < (i:ℝ) := (exp_pos _).trans h
  let _ : NeZero i := ⟨(Nat.cast_pos.mp he).ne'⟩
  apply spread_of_gap P
  rw [mul_comm _ (log i)]
  exact (div_lt_iff₀ (sub_pos.mpr hw)).mp ((lt_log_iff_exp_lt he).mpr h)

/-- Every cold price must distinguish full-rank tensors by arbitrarily
large amounts, without assuming any arithmetic transfer. -/
theorem spread_eventually (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (D : ℝ) :
    ∃ r : ℕ, ∀ n ≥ r, Spread (planar P a b c) n D := by
  rcases two_cheaper hab hbc hca with h|h|h
  · exact spread_eventually_ordered P h D
  · rw [show ({a,b,c}:Finset Plane) = {b,c,a} from by
      ext; simp [or_left_comm,or_comm]] at h
    obtain ⟨r,hr⟩ := spread_eventually_ordered P h D
    exact ⟨r,fun i hi => Spread.turn (by rw [turn_planar]; exact hr i hi)⟩
  · rw [show ({a,b,c}:Finset Plane) = {c,a,b} from by
      ext; simp [or_left_comm,or_comm]] at h
    obtain ⟨r,hr⟩ := spread_eventually_ordered P h D
    exact ⟨r,fun i hi => Spread.turn (Spread.turn (by
      rw [turn_planar,turn_planar]; exact hr i hi))⟩

theorem not_rank_only (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ RankOnly (planar P a b c) := by
  intro h
  obtain ⟨r,hr⟩ := spread_eventually P hab hbc hca 0
  obtain ⟨T,ht,he⟩ := hr (r+1) (Nat.le_succ r)
  rw [WithBot.coe_zero,add_zero,h _ T ghz (ht.trans profile_ghz.symm)] at he
  exact (lt_irrefl _) he

#print axioms spread_eventually
#print axioms not_rank_only
end ABCHeight.Cuts
