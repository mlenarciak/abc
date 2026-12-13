import JetCut
import JointSearch

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The comparison and dyadic decoding are as in Effective/Search.
   The smaller search interval uses the variable jet radius and a clipped
   count with both binary and affine control of the index. -/

namespace ABCHeight.Jet

open Real TwoNorms.Benchmark OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

variable {p q : ℕ} {t : RawTriple}

def searchLimit (p q : ℕ) := 3 ^ tower (searchIndex p q)

def maximizers (p q : ℕ) : List RawTriple :=
  let cs := candidates (searchLimit p q)
  cs.filter (fun t => cs.all (fun u => compareLE p q u t))

def bestPower (p q : ℕ) : ℕ × ℕ := powerCode p q ((maximizers p q).headD (1,1,2))

lemma limit_le_search (hp : 0 < p) (hq : 0 < q) :
    limit ((p:ℝ)/q) ≤ searchLimit p q := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (search_ok hp hq)
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left hm 50)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left ht 3)
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hc

private lemma den_pos (p q : ℕ) (t : RawTriple) : 0 < (powerCode p q t).2 :=
  pow_pos (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos) _

private lemma ratio_nonneg (δ : ℝ) (t : RawTriple) : 0 ≤ ratio δ t := by
  unfold ratio
  positivity

theorem mem_maximizers (hp : 0 < p) (hq : 0 < q) :
    t ∈ maximizers p q ↔ Admissible t ∧ ratio ((p:ℝ)/q) t = optimum ((p:ℝ)/q) := by
  have hδ : 0 < (p:ℝ)/q := by positivity
  have hi := limit_le_search hp hq
  simp only [maximizers,List.mem_filter,List.all_eq_true,Joint.mem_finite_list,
    Joint.compareLE_iff _ hq]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨u,hu,e⟩ := (greatest hδ).1
    refine ⟨ht.1,(Joint.global_upper hδ ht.1).antisymm ?_⟩
    rw [← e]
    exact h u ⟨hu.1,hu.2.trans_le hi⟩
  · rintro ⟨ht,e⟩
    refine ⟨⟨ht,(localize hδ ht e).2.trans_le hi⟩,?_⟩
    exact fun _ hu => (Joint.global_upper hδ hu.1).trans_eq e.symm

theorem maximizers_ne_nil (hp : 0 < p) (hq : 0 < q) : maximizers p q ≠ [] := by
  obtain ⟨t,ht,e⟩ := (greatest (show 0 < (p:ℝ)/q by positivity)).1
  exact List.ne_nil_of_mem ((mem_maximizers hp hq).mpr ⟨ht.1,e⟩)

private lemma headD_mem {l : List RawTriple} (h : l ≠ []) (z : RawTriple) :
    l.headD z ∈ l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a l => exact List.mem_cons_self

theorem bestPower_spec (hp : 0 < p) (hq : 0 < q) :
    let δ := (p : ℝ) / q
    let v := bestPower p q
    0 < v.2 ∧
    optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
    optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
    ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊ := by
  intro δ v
  let t := (maximizers p q).headD (1, 1, 2)
  have ht : t ∈ maximizers p q := headD_mem (maximizers_ne_nil hp hq) _
  have hv : 0 < v.2 := den_pos p q t
  have e : optimum δ ^ q = (v.1 : ℝ) / v.2 := by
    rw [← ((mem_maximizers hp hq).mp ht).2]
    exact Joint.pow_ratio p hq t
  have hopt : 0 ≤ optimum δ := by rw [← ((mem_maximizers hp hq).mp ht).2]; exact ratio_nonneg _ _
  refine ⟨hv, e, ?_, Joint.dyadic_eq hq v hv hopt e⟩
  rw [← e, Real.pow_rpow_inv_natCast hopt hq.ne']

#print axioms limit_le_search
#print axioms mem_maximizers
#print axioms bestPower_spec

end ABCHeight.Jet
