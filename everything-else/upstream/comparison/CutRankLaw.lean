module

/- Passage from positive integer ranks to the calibrated log-profile
   axioms of CutLaw.lean. -/

public import CutRigidity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ABCHeight.CutPrice

open Finset

@[expose] public section

noncomputable def bits (n : ℕ) : ℝ := Real.log n / Real.log 2

/-- Raw rank-only rule for a class of nonzero tensors on a fixed set of
parties. Monotonicity is only needed on label restrictions and block
projections. Tensor product and direct sum are described by their exact
effects on each positive integer flattening rank. -/
structure RankRule (α T : Type) [Fintype α] [DecidableEq α] where
  rank : T → Cut α → ℕ
  pos : ∀ X i, 0 < rank X i
  price : T → ℝ
  rank_only : ∀ X Y, rank X = rank Y → price X = price Y
  product : ∀ X Y, ∃ Z, (∀ i, rank Z i = rank X i * rank Y i) ∧ price Z = price X + price Y
  label : Finset α → ℕ → T
  label_rank : ∀ S n, 0 < n → ∀ i, rank (label S n) i = if Disjoint S i.val then 1 else n
  label_mono : ∀ S m n, 0 < m → m ≤ n → price (label S m) ≤ price (label S n)
  full : price (label univ 2) = 1
  direct : ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y, ∃ Z,
      (∀ i, rank Z i = rank X i + rank Y i) ∧
      max (price X) (price Y) ≤ price Z ∧ price Z ≤ max (price X) (price Y) + C

variable {α T : Type} [Fintype α] [DecidableEq α]

namespace RankRule

private theorem two_log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem bits_one : bits 1 = 0 := by simp [bits]
private theorem bits_two : bits 2 = 1 := by
  simp [bits,div_self (ne_of_gt two_log_pos)]

private theorem bits_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    bits (m*n) = bits m + bits n := by
  rw [bits,bits,bits,Nat.cast_mul,Real.log_mul (by exact_mod_cast hm.ne')
    (by exact_mod_cast hn.ne'),add_div]

private theorem bits_strict {m n : ℕ} (hm : 0 < m) (h : m < n) : bits m < bits n := by
  apply div_lt_div_of_pos_right _ two_log_pos
  exact Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast h)

private theorem bits_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : bits m ≤ bits n :=
  h.eq_or_lt.elim (fun e => le_of_eq (congrArg bits e)) (fun e => (bits_strict hm e).le)

private theorem bits_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |bits (m+n)-max (bits m) (bits n)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le
    (bits_mono hm (by omega)) (bits_mono hn (by omega)))),sub_le_iff_le_add]
  rcases le_total m n with h|h
  · rw [max_eq_right (bits_mono hm h),← bits_two,
        ← bits_mul (by decide : 0 < 2) hn]
    exact bits_mono (by omega) (by omega)
  · rw [max_eq_left (bits_mono hn h),← bits_two,
        ← bits_mul (by decide : 0 < 2) hm]
    exact bits_mono (by omega) (by omega)

variable (P : RankRule α T)

private theorem prod_label (S : Finset α) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    P.price (P.label S (m*n)) = P.price (P.label S m) + P.price (P.label S n) := by
  obtain ⟨Z,hz,hp⟩ := P.product (P.label S m) (P.label S n)
  rw [← hp]
  apply P.rank_only
  funext i
  rw [hz,P.label_rank _ _ hm,P.label_rank _ _ hn,P.label_rank _ _ (Nat.mul_pos hm hn)]
  split <;> simp

private theorem one_label (S : Finset α) : P.price (P.label S 1) = 0 := by
  have e := P.prod_label S zero_lt_one zero_lt_one
  rw [one_mul] at e
  exact (add_eq_left.mp e.symm)

private theorem label_pow (S : Finset α) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    P.price (P.label S (n^k)) = k * P.price (P.label S n) := by
  induction k with
  | zero => simp [P.one_label]
  | succ k ih =>
    rw [pow_succ,P.prod_label _ (pow_pos hn _) hn,ih,Nat.cast_succ,add_mul,one_mul]

private theorem bits_pow {n : ℕ} (hn : 0 < n) (k : ℕ) : bits (n^k) = k*bits n := by
  induction k with
  | zero => simp [bits_one]
  | succ k ih =>
    rw [pow_succ,bits_mul (pow_pos hn _) hn,ih,Nat.cast_succ,add_mul,one_mul]

/-- Monotonicity of shared-label prices in their alphabet, combined
with product additivity and rank dependence, gives exact calibration. -/
theorem calibrated (S : Finset α) {n : ℕ} (hn : 0 < n) :
    P.price (P.label S n) = bits n * P.price (P.label S 2) := by
  let c := P.price (P.label S 2)
  have hc : 0 ≤ c := by
    simpa [P.one_label] using P.label_mono S 1 2 zero_lt_one (by decide)
  by_contra ng
  have hp := abs_pos.mpr (sub_ne_zero.mpr ng)
  obtain ⟨k,hk⟩ := exists_nat_gt (c/|P.price (P.label S n)-bits n*c|)
  rw [div_lt_iff₀ hp,← abs_of_nonneg (Nat.cast_nonneg k (α := ℝ)),← abs_mul] at hk
  let b := Nat.log 2 (n^k)
  have h2 : (0:ℕ) < 2 := by decide
  have lo : 2^b ≤ n^k := Nat.pow_log_le_self _ (pow_pos hn _).ne'
  have hi : n^k ≤ 2^(b+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have u := P.label_mono S _ _ (pow_pos h2 b) lo
  have v := P.label_mono S _ _ (pow_pos hn _) hi
  rw [P.label_pow _ h2,P.label_pow _ hn] at u
  rw [P.label_pow _ h2,P.label_pow _ hn,Nat.cast_succ] at v
  have u' := bits_mono (pow_pos h2 _) lo
  have v' := bits_mono (pow_pos hn _) hi
  rw [bits_pow h2,bits_pow hn,bits_two,mul_one] at u'
  rw [bits_pow h2,bits_pow hn,bits_two,mul_one,Nat.cast_succ] at v'
  apply hk.not_ge
  apply abs_le.mpr
  constructor
  · linear_combination u + mul_le_mul_of_nonneg_right v' hc
  · linear_combination v + mul_le_mul_of_nonneg_right u' hc

noncomputable def logLaw : Law α T where
  rank := fun X i => bits (P.rank X i)
  price := P.price
  rate := fun S => P.price (P.label S 2)
  normalized := P.full
  rank_only := by
    intro X Y e
    apply P.rank_only
    funext i
    have same : bits (P.rank X i) = bits (P.rank Y i) := congrFun e i
    rcases lt_trichotomy (P.rank X i) (P.rank Y i) with h|h|h
    · exact ((bits_strict (P.pos X i) h).ne same).elim
    · exact h
    · exact ((bits_strict (P.pos Y i) h).ne same.symm).elim
  unit := by
    refine ⟨P.label univ 1,?_,P.one_label univ⟩
    funext i
    simp [P.label_rank _ _ zero_lt_one,bits_one]
  product := by
    intro X Y
    obtain ⟨Z,hz,hp⟩ := P.product X Y
    exact ⟨Z,funext fun i => by
      simpa only [hz, Pi.add_apply] using bits_mul (P.pos X i) (P.pos Y i),hp⟩
  share := by
    intro S q hq
    have hex : ∃ n, 0 < n ∧ q = bits n := by
      rcases hq with h|⟨X,B,h⟩
      · exact ⟨2,by decide,h.trans bits_two.symm⟩
      · exact ⟨_,P.pos X B,h⟩
    obtain ⟨n,hn,rfl⟩ := hex
    refine ⟨P.label S n,fun i => ?_,P.calibrated S hn⟩
    rw [P.label_rank _ _ hn,crosses]
    split <;> simp [bits_one]

theorem joined : P.logLaw.BoundedJoin := by
  obtain ⟨C,hC,join⟩ := P.direct
  refine ⟨max C 1, hC.trans (le_max_left ..),fun X Y => ?_⟩
  obtain ⟨Z,hz,lo,hi⟩ := join X Y
  refine ⟨Z,fun i => ?_,?_⟩
  · change |bits (P.rank Z i) - max (bits (P.rank X i)) (bits (P.rank Y i))| ≤ _
    rw [hz]
    exact (bits_sum (P.pos X i) (P.pos Y i)).trans (le_max_right ..)
  · change |P.price Z - max (P.price X) (P.price Y)| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    exact (sub_le_iff_le_add'.mpr hi).trans (le_max_left ..)

/-- Classification for positive integer flattening ranks. -/
theorem classification : ∃ B, ∀ X, P.price X = bits (P.rank X B) :=
  P.logLaw.single_cut P.joined

end RankRule

#print axioms RankRule.classification

end

end ABCHeight.CutPrice
