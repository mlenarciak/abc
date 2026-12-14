import ABCHeight.Interpolation.FrobeniusChart

/-!
# Low slots as short polynomials in the high slots

For a low index i+1 take the first d consecutive powers of p that
send it above the cutoff. Every resulting slot lies between k+1 and r.
Moore interpolation then expresses the desired low coordinate.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

lemma low_window {p d r i : ℕ} (hp : p.Prime) (hi : i < r / p^d) :
    ∃ (m : ℕ) (b j : Fin d → ℕ), ∀ l : Fin d,
      (1 ≤ b l ∧ b l ≤ r) ∧ j l ∈ Ico (r/p^d) r ∧
        j l + 1 = p^(b l) * (i+1) ∧ r+(r-b l) = m+l.val := by
  let k := r/p^d
  have hex : ∃ t, k < p^t * (i+1) := by
    exact ⟨k, (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_mul_of_pos_right _ (by omega))⟩
  let t := Nat.find hex
  have ht : k < p^t * (i+1) := Nat.find_spec hex
  have htpos : 1 ≤ t := by
    by_contra! h
    rw [show t = 0 by omega, pow_zero, one_mul] at ht
    exact ht.not_ge hi
  have ht' : p^(t-1)*(i+1) ≤ k :=
    le_of_not_gt (Nat.find_min hex (show t - 1 < t by omega))
  let u := t-1+d
  have hu : p^u*(i+1) ≤ r := by
    rw [show u = t-1+d from rfl, pow_add, mul_right_comm]
    exact (Nat.le_div_iff_mul_le (pow_pos hp.pos d)).mp ht'
  have hur : u ≤ r :=
    (Nat.lt_pow_self hp.one_lt).le.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hu)
  let b (l : Fin d) := u - l.val
  let j (l : Fin d) := p^(b l)*(i+1)-1
  refine ⟨r+(r-u),b,j,fun l => ?_⟩
  have hb : t ≤ b l ∧ b l ≤ u := by unfold b u; omega
  have hlow : k < p^(b l)*(i+1) :=
    ht.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hb.1))
  have hhigh : p^(b l)*(i+1) ≤ r :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hb.2)).trans hu
  refine ⟨⟨by omega,by omega⟩,mem_Ico.mpr ?_,?_,?_⟩
  · change k ≤ _ ∧ _
    unfold j
    omega
  · unfold j
    omega
  · unfold b
    omega

variable {K : Type*} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]

private lemma short_support {j m : ℕ} {a : K} {e : Exp}
    (h : e ∈ (C a * X j ^ m : MP K).support) : ordinary e ≤ m := by
  refine ((Envelope.constant (j+1) (fun _ => 1) a).mul
    ((Envelope.var _ _ (Nat.lt_succ_self j)).pow m)).upper _ h |>.trans ?_
  simp

lemma low_coordinate {v : Fin d → K} (hv : IndependentMarks p v)
    {r i : ℕ} (hi : i < r / p^d) {x : ℕ → Fin d} {W : ℕ → MP K}
    (hw : ∀ j ∈ Ico (r/p^d) r, W j = powSums (r-r/p^d) (twist p r (v ∘ x)) j) :
    ∃ Z : MP K, (∀ e ∈ Z.support, p*ordinary e ≤ p^r) ∧
      aeval W Z = expand (p^r) (powSums (r-r/p^d) (twist p (r+r) (v ∘ x)) i) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m,b,j,h⟩ := low_window hp hi
  obtain ⟨a,ha⟩ := moore_span hv m (fun l => v l ^ p^(r+r))
  refine ⟨∑ l, C (a l) * X (j l) ^ p^(r-b l),?_,?_⟩
  · intro e he
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp (support_sum he)
    have hle := Nat.mul_le_mul_left p (short_support hl)
    refine hle.trans ?_
    rw [← pow_succ']
    have hh := (h l).1
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · have hs : ∑ l, C (a l) * powSums (r-r/p^d) (twist p (m+l.val) (v ∘ x)) i =
        powSums (r-r/p^d) (twist p (r+r) (v ∘ x)) i := by
      exact powSums_linear (u:=fun l => twist p (m+l.val) (v ∘ x)) (fun a => ha (x a))
    rw [← hs, map_sum, map_sum]
    refine sum_congr rfl fun l _ => ?_
    obtain ⟨hb,hj,hje,hm⟩ := h l
    rw [map_mul, map_pow, aeval_C, aeval_X, hw _ hj, powSums_twist _ hb.2 hje, hm,
      map_mul (expand _), expand_C]
    rfl

end ABCHeight.Interpolation
