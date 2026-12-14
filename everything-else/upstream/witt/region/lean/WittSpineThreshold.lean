import WittSpineGreedy

/-! # Replacing all subindices by one greedy maximum -/

namespace ABCHeight.WittArc.Spine

variable {p b d h U x y a N M : ℕ}

def Threshold (p h U : ℕ) : Prop :=
  U < p^(h-1) ∧ lowerCapacity p h (p*U) < p^h ∧ p^h ≤ lowerCapacity p h (p*(U+1))

lemma Threshold.at_index (H : Threshold p h U) :
    lowerCapacity p h (p*x) < p^h ↔ x ≤ U := by
  constructor
  · intro hx
    by_contra! hlt
    exact hx.not_ge (H.2.2.trans (lowerCapacity_mono p h (Nat.mul_le_mul_left _ hlt)))
  · intro hx
    exact (lowerCapacity_mono p h (Nat.mul_le_mul_left _ hx)).trans_lt H.2.1

variable [Fact p.Prime]

lemma Threshold.scaled (H : Threshold p h U) :
    ScaledBudget p h b N M ↔
      (h+2)*(p^(h-1)*b)+greedy p (h-1) N U ≤ N+M := by
  obtain ⟨hl,hu,hw⟩ := greedy_max N H.1
  constructor
  · intro G
    exact G _ (hl.trans_lt H.1) hu (H.at_index.mpr hl)
  · intro G j _ hj hf
    exact (Nat.add_le_add_left (hw j (H.at_index.mp hf) hj) _).trans G

omit [Fact p.Prime] in
lemma cap_step_monotone (hh : 0 < h) (hxy : x ≤ y) :
    lowerCapacity p h (p*(a+x))+p*y ≤ lowerCapacity p h (p*(a+y))+p*x := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [lowerCapacity,lowerCapacity,Finset.sum_range_succ',Finset.sum_range_succ',
    pow_zero,Nat.div_one,Nat.div_one,one_mul,one_mul]
  have h : p*(a+x) ≤ p*(a+y) := Nat.mul_le_mul_left _ (by omega)
  have he : p*(a+x)+p*y ≤ p*(a+y)+p*x := by rw [mul_add,mul_add]; omega
  rw [Nat.add_assoc,Nat.add_assoc]
  exact Nat.add_le_add (Finset.sum_le_sum fun _ _ =>
    Nat.mul_le_mul_left _ (Nat.div_le_div_right h)) he

lemma greedy_shift (hz : ¬ p ∣ x.choose y) (hu : U < p^d) (hy : y ≤ U)
    (hw : a ≤ x) :
    y ≤ greedy p d a U + (x-a) := by
  rw [← Nat.add_sub_of_le hw] at hz
  obtain ⟨u,v,he,hu',hv'⟩ := binomial_split hz
  have h1 := (greedy_max a hu).2.2 u (by omega) hu'
  have h2 := binom_le hv'
  omega

end ABCHeight.WittArc.Spine
