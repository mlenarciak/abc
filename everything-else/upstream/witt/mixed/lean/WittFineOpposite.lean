import WittFineChart

/-! # Projecting a graded index preserves the opposite cap -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Fine

open Finset Polynomial
variable {k : Type*} [Field k] [Infinite k] {m D p : ℕ}

lemma small_coefficient (P : k → Polynomial k) (hdeg : ∀ x, (P x).natDegree ≤ D)
    (h : ∀ t : k, Small m (fun x => (P x).eval t)) (r : ℕ) :
    Small m (fun x => (P x).coeff r) := by
  classical
  obtain ⟨s,_,hs⟩ := (Set.infinite_univ : (Set.univ : Set k).Infinite).exists_subset_card_eq (D+1)
  unfold Small at h
  choose Q hQ he using h
  let c (t : k) := (Lagrange.basis s id t).coeff r
  refine ⟨∑ t ∈ s, C (c t) * Q t, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_C_mul_le _ _).trans (hQ t)
  intro x
  have hd : (P x).degree < (s.card : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [hs]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hdeg x))
  have hi : Set.InjOn (id : k → k) s := Set.injOn_id _
  dsimp only
  rw [Lagrange.eq_interpolate hi hd,Lagrange.interpolate_apply,finsetSum_coeff,eval_finsetSum]
  refine sum_congr rfl fun t _ => ?_
  rw [eval_mul,eval_C,he,coeff_C_mul,mul_comm]
  rfl

omit [Infinite k] in
lemma small_finite_sum {ι : Type*} (s : Finset ι) (g : ι → k → k)
    (hg : ∀ i, Small m (g i)) : Small m (fun x => ∑ i ∈ s, g i x) := by
  unfold Small at hg
  choose P hP he using hg
  refine ⟨∑ i ∈ s, P i,natDegree_sum_le_of_forall_le s P (fun i _ => hP i),?_⟩
  intro x
  rw [eval_finsetSum]
  exact sum_congr rfl fun i _ => he i x

lemma small_graded {ι : Type*} (s : Finset ι) (d : ι → ℕ) (g : ι → k → k)
    (h : ∀ t : k, Small m (fun x => ∑ i ∈ s, t^(d i)*g i x))
    (q : ℕ → Prop) [DecidablePred q] :
    Small m (fun x => ∑ i ∈ s with q (d i), g i x) := by
  classical
  let P (x : k) := ∑ i ∈ s, monomial (d i) (g i x)
  let F (r : ℕ) (x : k) := ∑ i ∈ s with d i = r, g i x
  have he (t : k) : Small m (fun x => (P x).eval t) := by
    simpa only [P,eval_finsetSum,eval_monomial,mul_comm] using h t
  have hd (x : k) : (P x).natDegree ≤ s.sup d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_monomial_le _).trans (le_sup hi)
  have hc (r : ℕ) : Small m (F r) := by
    have hg : F r = fun x => (P x).coeff r := by
      funext x
      unfold F P
      rw [sum_filter,finsetSum_coeff]
      refine sum_congr rfl fun i _ => ?_
      rw [coeff_monomial]
    rw [hg]
    exact small_coefficient P hd he r
  let u := (s.image d).filter q
  have H (x : k) : ∑ r ∈ u, F r x = ∑ i ∈ s with q (d i), g i x := by
    unfold F
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
    intro i hi
    rw [show u=(s.image d).filter q from rfl,mem_filter,and_iff_right (mem_image_of_mem d hi)]
  simpa only [H] using small_finite_sum u F hc

variable [Fact p.Prime] [CharP k p] {h i r : ℕ} {d : Exp} {Q : MP k}

omit [Infinite k] in
lemma active_chart_iff :
    Active (weights p Q) (chart p h Q) i d ↔ d ∈ (chart p h Q i).support :=
  ⟨fun h => h.2,fun hd => ⟨chart_weights hd,hd⟩⟩

omit [Infinite k] in
lemma terms_select (p : ℕ) [Fact p.Prime] [CharP k p] (h r : ℕ) (Q : MP k) :
    endTerms (weights p (selectA p r Q)) (chart p h (selectA p r Q)) =
       (endTerms (weights p Q) (chart p h Q)).filter (fun u => Index p u.1 u.2%p^2 = r) := by
  ext u
  rw [mem_filter,mem_endTerms,mem_endTerms,active_chart_iff,active_chart_iff,
    MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,chart_selectA]
  split <;> simp_all

lemma opposite_select (H : Opposite p (weights p Q) (chart p h Q) m) (r : ℕ) :
    Opposite p (weights p (selectA p r Q)) (chart p h (selectA p r Q)) m := by
  intro W
  let I := weights p Q
  let f := chart p h Q
  have hs := small_graded (endTerms I f) (fun u => Index p u.1 u.2)
    (endValue p f W) (H.scaled W) (fun d => d%p^2=r)
  obtain ⟨P,hP,hval⟩ := hs
  refine ⟨P,hP,?_⟩
  intro x
  have ht := end_scaled W (chart p h (selectA p r Q)) (weights p (selectA p r Q)) 1 x
  simp only [one_pow,map_one,one_mul] at ht
  rw [ht,terms_select,hval]
  refine sum_congr rfl fun u hu => ?_
  rw [endValue,endValue,chart_selectA,ite_eq_left (mem_filter.mp hu).2]

end ABCHeight.InverseWitt.Mixed.Fine
