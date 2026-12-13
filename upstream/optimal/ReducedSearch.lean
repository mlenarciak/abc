import WitnessTail
import OAI.NumberTheory.ABC.Effective.OptimalMultiplier
import OAI.NumberTheory.ABC.Effective.Search

/-!
The reduced search uses the list and exact integer comparison in
OpenAI's Effective.Statement and the list lemmas proved in Search.
The tail theorem here uses the local signed proof's threshold.
-/
namespace ABCHeight.Direct

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective TwoNorms.Benchmark Real

def globalBest (ε : ℝ) (t : RawTriple) : Prop :=
  Admissible t ∧ ∀ u, Admissible u → ratio ε u ≤ ratio ε t

theorem witness_inside (j : ℕ) : witness ∈ candidates (3 ^ tower j) := by
  refine mem_candidates.mpr ⟨witness_ok, ?_⟩
  exact lt_of_lt_of_le (by decide : 9 < 3^8)
    (Nat.pow_le_pow_right (by decide) (tower_big j))

theorem above {t : RawTriple} {j : ℕ} (h : 3 ^ tower j ≤ t.2.2) :
    (tower j:ℝ) ≤ log t.2.2 := by
  refine le_trans ?_ (Real.log_le_log (by positivity : 0 < (3:ℝ)^tower j)
    (show (3:ℝ)^tower j ≤ t.2.2 by exact_mod_cast h))
  rw [Real.log_pow]
  exact le_mul_of_one_le_right (by positivity) (by linarith [Real.log_three_gt_d9])

theorem global_iff_local {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {t : RawTriple} :
    globalBest ε t ↔ t ∈ candidates (3^tower j) ∧
      ∀ u ∈ candidates (3^tower j), ratio ε u ≤ ratio ε t := by
  constructor
  · rintro ⟨ht,hmax⟩
    refine ⟨mem_candidates.mpr ⟨ht,lt_of_not_ge ?_⟩,fun u hu => hmax _ (mem_candidates.mp hu).1⟩
    intro h
    exact (witness_dominates he hj ht (above h)).not_ge (hmax _ witness_ok)
  · rintro ⟨ht,hmax⟩
    refine ⟨(mem_candidates.mp ht).1,fun u hu => ?_⟩
    by_cases h : u.2.2 < 3 ^ tower j
    · exact hmax u (mem_candidates.mpr ⟨hu,h⟩)
    · exact (witness_dominates he hj hu (above (le_of_not_gt h))).le.trans
        (hmax _ (witness_inside j))

theorem best_exists {ε : ℝ} (he : 0 < ε) : ∃ t, globalBest ε t := by
  let j := smallest ε
  let l := candidates (3^tower j)
  have hn : l.toFinset.Nonempty := ⟨witness,List.mem_toFinset.mpr (witness_inside j)⟩
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image l.toFinset (ratio ε) hn
  simp only [List.mem_toFinset] at ht hm
  exact ⟨t,(global_iff_local he (minimal he)).mpr ⟨ht,hm⟩⟩

def reducedWinners (p q : ℕ) : List RawTriple :=
  let li := candidates (ABCHeight.Direct.cutoff p q)
  li.filter (fun t => li.all (fun u => compareLE p q u t))

theorem reduced_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {t : RawTriple} :
    t ∈ reducedWinners p q ↔ globalBest ((p:ℝ)/q) t := by
  rw [global_iff_local (by positivity) (index_ok hp hq)]
  simp only [reducedWinners, ABCHeight.Direct.cutoff, List.mem_filter, List.all_eq_true,
    compareLE_iff p hq]

theorem reduced_nonempty {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    reducedWinners p q ≠ [] := by
  obtain ⟨t,ht⟩ := best_exists (ε:=(p:ℝ)/q) (by positivity)
  exact List.ne_nil_of_mem ((reduced_iff hp hq).mpr ht)

theorem least_multiplier {ε : ℝ} {t : RawTriple} (h : globalBest ε t) :
    IsLeast (multipliers ε) (ratio ε t) := by
  have hd (a b c : ℕ) : 0 < (radical (a*b*c):ℝ)^(1+ε) := by
    have hr : 0 < radical (a*b*c) :=
      Finset.prod_pos fun _ hy => (Nat.prime_of_mem_primeFactors hy).pos
    positivity
  constructor
  · intro a b c ht
    exact (div_le_iff₀ (hd a b c)).mp (h.2 _ ht)
  · intro x hx
    rcases t with ⟨a,b,c⟩
    exact (div_le_iff₀ (hd a b c)).mpr (hx a b c h.1)

#print axioms reduced_iff
#print axioms reduced_nonempty
#print axioms least_multiplier

end ABCHeight.Direct
