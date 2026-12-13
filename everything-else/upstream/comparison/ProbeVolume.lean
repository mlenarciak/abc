import Mathlib.Tactic.Tauto
import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
A determinant test for simultaneous local savings.
Rows outside J are the fixed old basis and the new difference basis.
Rows in J have different integral representatives modulo their rational span.
-/
namespace ProbeVolume

open Finset Matrix

private lemma lcm_pow (a b k : ℕ) :
    Nat.lcm a b ^ k = Nat.lcm (a^k) (b^k) := by
  by_cases hk : k = 0
  · simp [hk]
  by_cases ha : a = 0
  · simp [ha,hk]
  by_cases hb : b = 0
  · simp [hb,hk]
  refine Nat.eq_of_factorization_eq (pow_ne_zero _ (Nat.lcm_ne_zero ha hb))
    (Nat.lcm_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) fun p => ?_
  rw [Nat.factorization_pow, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul]
  exact Nat.mul_max_mul_left .. |>.symm

lemma lcm_pow_dvd {ι : Type*} (s : Finset ι) (d : ι → ℕ) (k n : ℕ)
    (h : ∀ i ∈ s, d i ^ k ∣ n) : s.lcm d ^ k ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.lcm_insert]
    change Nat.lcm (d i) (t.lcm d) ^ k ∣ n
    rw [lcm_pow]
    exact Nat.lcm_dvd (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable {n : Type*} [DecidableEq n] [Fintype n]

lemma replace_det (M N : Matrix n n ℚ) (S J : Finset n)
    (disj : Disjoint S J) (fixed : ∀ i ∉ J, N i = M i)
    (lift : ∀ i ∈ J, ∃ c : n → ℚ, N i = M i + ∑ j ∈ S, c j • M j) :
    N.det = M.det := by
  induction J using Finset.induction_on generalizing M with
  | empty =>
    have : N = M := funext fun i => fixed i (notMem_empty i)
    rw [this]
  | @insert i t hi ih =>
    have hS : i ∉ S := fun h =>
      Finset.disjoint_left.mp disj h (mem_insert_self ..)
    have hD : Disjoint S t := disjoint_left.mpr fun _ h h' =>
      disjoint_left.mp disj h (mem_insert_of_mem h')
    have hj (j) (h : j ≠ i) : M.updateRow i (N i) j = M j := by simp [h]
    have hfix (j) (h : j ∉ t) : N j = M.updateRow i (N i) j := by
      by_cases hji : j = i
      · simp [hji]
      · rw [hj _ hji, fixed j (by simp [hji,h])]
    have hl (j) (h : j ∈ t) : ∃ c : n → ℚ, N j =
        M.updateRow i (N i) j + ∑ k ∈ S, c k • M.updateRow i (N i) k := by
      obtain ⟨c,hc⟩ := lift j (mem_insert_of_mem h)
      refine ⟨c,?_⟩
      rw [hj _ (ne_of_mem_of_not_mem h hi), hc]
      refine congrArg (M j + ·) (sum_congr rfl fun k hk => ?_)
      rw [hj _ (ne_of_mem_of_not_mem hk hS)]
    refine (ih _ hD hfix hl).trans ?_
    obtain ⟨c,hc⟩ := lift i (mem_insert_self ..)
    rw [hc]
    simpa using det_updateRow_sum_aux M S hS c (1:ℚ)

lemma rows_dvd (N : Matrix n n ℤ) (J : Finset n) (d : ℕ)
    (div : ∀ i ∈ J, ∀ j, (d:ℤ) ∣ N i j) :
    d^J.card ∣ N.det.natAbs := by
  let v : n → ℤ := fun i => if i ∈ J then d else 1
  have hd : ∀ i j, v i ∣ N i j := by
    intro i j
    unfold v
    split
    · exact div i (by assumption) j
    · exact one_dvd _
  choose A hA using hd
  have hn : N = Matrix.of (fun i j => v i * (Matrix.of A) i j) := by
    ext i j
    exact hA i j
  have hv : ∏ i, v i = (d:ℤ)^J.card := by
    unfold v
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [← Int.ofNat_dvd_left, Nat.cast_pow, hn, det_mul_column, hv]
  exact dvd_mul_right _ _

/-- Archimedean estimate, with an elementary factorial cost. -/
lemma arch (M : Matrix n n ℤ) (w : n → ℕ)
    (bound : ∀ i j, (M i j).natAbs ≤ w i) :
    M.det.natAbs ≤ (Fintype.card n).factorial * ∏ i, w i := by
  rw [← det_transpose, det_apply']
  refine (Int.natAbs_sum_le ..).trans ?_
  have h (σ : Equiv.Perm n) :
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, Mᵀ (σ i) i).natAbs ≤ ∏ i, w i := by
    rw [Int.natAbs_mul, Int.units_natAbs, one_mul]
    change Int.natAbsHom (∏ i, Mᵀ (σ i) i) ≤ _
    rw [map_prod]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => bound i (σ i)
  simpa only [Int.cast_id, sum_const, card_univ, smul_eq_mul, Fintype.card_perm] using
    sum_le_sum (s:=univ) (fun σ _ => h σ)

/-- For each local choice the same marked rows have integral representatives,
divisible by d, modulo the rational span of the fixed rows. -/
def Admits (M : Matrix n n ℤ) (J : Finset n) (d : ℕ) : Prop :=
  ∃ N : Matrix n n ℤ, (∀ i ∈ J, ∀ j, (d:ℤ) ∣ N i j) ∧
    (∀ i ∉ J, N i = M i) ∧
    ∀ i ∈ J, ∃ c : n → ℚ,
      (N.map (Int.castRingHom ℚ)) i =
        (M.map (Int.castRingHom ℚ)) i +
          ∑ j ∈ Jᶜ, c j • (M.map (Int.castRingHom ℚ)) j

theorem simultaneous {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (M : Matrix n n ℤ) (J : Finset n)
    (rep : ∀ a ∈ s, Admits M J (d a)) :
    s.lcm d ^ J.card ∣ M.det.natAbs := by
  apply lcm_pow_dvd
  intro a ha
  obtain ⟨N,hn,hfix,hl⟩ := rep a ha
  have he : N.det = M.det := by
    apply Int.cast_injective (α := ℚ)
    change Int.castRingHom ℚ N.det = Int.castRingHom ℚ M.det
    rw [RingHom.map_det,RingHom.map_det]
    refine replace_det _ _ Jᶜ J disjoint_compl_left ?_ hl
    intro i hi
    ext j
    change (N i j : ℚ) = (M i j : ℚ)
    rw [hfix i hi]
  rw [← he]
  exact rows_dvd N J _ hn

/-- A nonzero witness must pay for all choices simultaneously. -/
theorem budget {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (M : Matrix n n ℤ) (J : Finset n)
    (rep : ∀ a ∈ s, Admits M J (d a)) (nonzero : M.det ≠ 0)
    (w : n → ℕ) (bound : ∀ i j, (M i j).natAbs ≤ w i) :
    s.lcm d ^ J.card ≤ (Fintype.card n).factorial * ∏ i, w i :=
  (Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (simultaneous s d M J rep)).trans
    (arch M w bound)

#print axioms budget

theorem arch_three
    (M : Matrix n n ℤ) (S K J : Finset n)
    (cover : S ∪ K ∪ J = univ) (sk : Disjoint S K) (sj : Disjoint (S ∪ K) J)
    (a b m : ℕ)
    (small : ∀ i ∈ S, ∀ j, (M i j).natAbs ≤ a)
    (diff : ∀ i ∈ K, ∀ j, (M i j).natAbs ≤ b)
    (archSmall : ∀ i ∈ J, ∀ j, (M i j).natAbs ≤ m) :
    M.det.natAbs ≤
      (Fintype.card n).factorial * (a ^ S.card * b ^ K.card * m ^ J.card) := by
  let w (i : n) := if i ∈ S then a else if i ∈ K then b else m
  have hw (i j) : (M i j).natAbs ≤ w i := by
    unfold w
    split
    · exact small _ (by assumption) j
    split
    · exact diff _ (by assumption) j
    have hu : i ∈ S ∪ K ∪ J := cover.symm ▸ mem_univ i
    rw [mem_union,mem_union] at hu
    exact archSmall i (by tauto) j
  have hs : ∏ i ∈ S, w i = a ^ S.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [w,hi]
  have hk : ∏ i ∈ K, w i = b ^ K.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by
      simp [w,hi,disjoint_right.mp sk hi]
  have hj : ∏ i ∈ J, w i = m ^ J.card := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    have h := disjoint_right.mp sj hi
    simp only [mem_union, not_or] at h
    simp [w,h.1,h.2]
  refine (arch M w hw).trans ?_
  rw [← cover, prod_union sj, prod_union sk, hs,hk,hj]

/-- Three kinds of rows. S contains the old rows. K contains independent
differences. J contains representatives of a basis of the remaining quotient. -/
theorem rank_budget {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (M : Matrix n n ℤ) (S K J : Finset n)
    (cover : S ∪ K ∪ J = univ) (sk : Disjoint S K) (sj : Disjoint (S ∪ K) J)
    (rep : ∀ a ∈ s, Admits M J (d a)) (nonzero : M.det ≠ 0)
    (a b m : ℕ)
    (small : ∀ i ∈ S, ∀ j, (M i j).natAbs ≤ a)
    (diff : ∀ i ∈ K, ∀ j, (M i j).natAbs ≤ b)
    (archSmall : ∀ i ∈ J, ∀ j, (M i j).natAbs ≤ m) :
    s.lcm d ^ J.card ≤
      (Fintype.card n).factorial * (a ^ S.card * b ^ K.card * m ^ J.card) := by
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (simultaneous s d M J rep)).trans
    (arch_three M S K J cover sk sj a b m small diff archSmall)

#print axioms rank_budget

end ProbeVolume
