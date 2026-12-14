import WittTopDifference

/-! # Elimination of arbitrary dependence of the highest coefficient -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial WittVector Mesh Finset
variable {k : Type*} [Field k] {p b j h n m d : ℕ} {P Q : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

omit [Infinite k] in
lemma varies_exists (P : MP k) (j : ℕ) : ∃ d, Varies j d P := by
  refine ⟨∑ e ∈ P.support, e j, fun v => axis_bound ?_ v⟩
  intro e he
  exact single_le_sum (f := fun t => t j) (fun _ _ => Nat.zero_le _) he

omit [Infinite k] in
lemma taylor_drop {L : Polynomial k} (H : L.natDegree ≤ d) (t : k) :
    (Polynomial.taylor t L - L).natDegree ≤ d-1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Polynomial.coeff_sub,taylor_top (H.trans (by omega)),sub_self]

omit [Infinite k] in
lemma Varies.pos (H : Varies j d P) (hl : Local (j+1) P)
    (u : k) (v : ℕ → k)
    (hne : eval (update v j (v j+u)) P ≠ eval v P) :
    0 < d := by
  by_contra! h
  have he := taylor_drop (H v) u
  have hz : Polynomial.taylor u (axis j P v) = axis j P v := by
    ext i
    by_cases hi : i=0
    · subst i
      exact taylor_top ((H v).trans h) _
    · have ht := Polynomial.coeff_eq_zero_of_natDegree_lt
        (he.trans_lt (by omega : d-1 < i))
      rwa [Polynomial.coeff_sub,sub_eq_zero] at ht
  apply hne
  have hx := congrArg (Polynomial.eval (v j)) hz
  rw [Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,axis_eval,axis_eval] at hx
  exact hx.trans (hl _ _ fun i _ => by by_cases hi : i=j <;> simp [hi,update])

omit [Infinite k] in
lemma Local.witness (hl : Local (j+1) P) (hn : ¬ Local j P) :
    ∃ (u : k) (v : ℕ → k), eval (update v j (v j+u)) P ≠ eval v P := by
  unfold Local at hn
  push Not at hn
  obtain ⟨v,w,he,hn⟩ := hn
  refine ⟨w j-v j,v,fun ht => hn (ht.symm.trans (hl _ _ ?_))⟩
  intro i hi
  by_cases hu : i=j
  · simp [hu,update]
  · simpa only [update,ite_eq_right hu] using he i (by omega)

lemma descend (H : ∃ P : MP k, Admissible k p h b n m P ∧ Local (j+1) (slice h b P)) :
    ∃ P : MP k, Admissible k p h b n m P ∧ Local j (slice h b P) := by
  classical
  have HH : ∃ d, ∃ P : MP k, Admissible k p h b n m P ∧ Local (j+1) (slice h b P) ∧
        Varies j d (slice h b P) := by
    obtain ⟨P,hP,hL⟩ := H
    obtain ⟨d,hd⟩ := varies_exists (slice h b P) j
    exact ⟨d,P,hP,hL,hd⟩
  let d := Nat.find HH
  obtain ⟨P,hP,hL,hD⟩ := Nat.find_spec HH
  change Varies j d (slice h b P) at hD
  refine ⟨P,hP,?_⟩
  by_contra hbad
  obtain ⟨u,v,hv⟩ := hL.witness hbad
  have hd := hD.pos hL u v hv
  let T := singleSlot p j u
  have hw : Admissible k p h b n m (act (h+1) T P - P) := by
    apply hP.difference
    refine ⟨v,?_⟩
    rw [hL _ _ (move_slot v j u)]
    exact hv
  have hL' : Local (j+1) (slice h b (act (h+1) T P - P)) := by
    intro w z he
    rw [hP.slot_eval hL,hP.slot_eval hL,hL _ _ he]
    apply congrArg (fun t => t - eval z (slice h b P))
    apply hL
    intro i hi
    simp [update,he i hi,he j (by omega)]
  have hD' : Varies j (d-1) (slice h b (act (h+1) T P - P)) := by
    intro w
    rw [hP.slot_axis hL]
    exact taylor_drop (hD _) _
  have hx : d ≤ d-1 := Nat.find_min' HH ⟨_,hw,hL',hD'⟩
  omega

theorem normalize (H : Admissible k p h b n m P) :
    ∃ Q : MP k, Admissible k p h b n m Q ∧ Local 0 (slice h b Q) := by
  have he (j : ℕ) : (∃ Q : MP k, Admissible k p h b n m Q ∧ Local j (slice h b Q)) →
       ∃ Q : MP k, Admissible k p h b n m Q ∧ Local 0 (slice h b Q) := by
    induction j with
    | zero => exact id
    | succ j ih => exact fun hh => ih (descend hh)
  exact he h ⟨P,H,slice_local H.1 b⟩

end ABCHeight.WittArc.TopTerm
