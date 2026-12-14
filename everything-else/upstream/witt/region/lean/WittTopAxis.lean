import WittTopTranslation

/-! # The polynomial in a single coordinate and its coefficients -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial Finset
variable {k : Type*} [Field k] {b h n : ℕ} {P Q : MP k}

def update (v : ℕ → k) (h : ℕ) (x : k) : ℕ → k := fun i => if i=h then x else v i

def piece (h b : ℕ) (P : MP k) : MP k :=
  selectTerms P (P.support.filter fun e => e h = b)

def axis (h : ℕ) (P : MP k) (v : ℕ → k) : Polynomial k :=
  ∑ e ∈ P.support,
    Polynomial.C (P.coeff e * ∏ j ∈ e.support, (update v h 1 j) ^ e j) *
      Polynomial.X ^ (e h)

def slice (h b : ℕ) (P : MP k) : MP k :=
  eval₂Hom C (fun i => if i=h then 1 else X i) (piece h b P)

lemma piece_mem (e : Exp) : e ∈ (piece h b P).support ↔ e ∈ P.support ∧ e h = b := by
  rw [piece,mem_selectTerms,mem_filter]
  exact ⟨fun h => h.1,fun h => ⟨h,h.1⟩⟩

lemma product_split (e : Exp) (h : ℕ) (v : ℕ → k) (x : k) :
    (∏ j ∈ e.support, update v h x j ^ e j) =
      (∏ j ∈ e.support, update v h 1 j ^ e j) * x ^ (e h) := by
  have he (j : ℕ) : update v h x j ^ e j =
      (update v h 1 j ^ e j) * (if j=h then x ^ e h else 1) := by
    by_cases hj : j=h
    · simp [hj,update]
    · simp [hj,update]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
  split
  · rfl
  · next hn =>
    rw [Finsupp.notMem_support_iff.mp hn,pow_zero]

lemma axis_eval (h : ℕ) (P : MP k) (v : ℕ → k) (x : k) :
    (axis h P v).eval x = eval (update v h x) P := by
  rw [axis,Polynomial.eval_finsetSum,eval_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,product_split e h v x,mul_assoc]

lemma axis_coeff (h b : ℕ) (P : MP k) (v : ℕ → k) :
    (axis h P v).coeff b = eval v (slice h b P) := by
  have he : (fun i => eval v (if i=h then 1 else X i)) = update v h 1 := by
    funext j
    by_cases hj : j=h <;> simp [update,hj]
  rw [axis,Polynomial.finsetSum_coeff,slice,eval_comp,he,piece,selectTerms,
    map_sum,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow,eval_monomial,Finsupp.prod]
  simp only [eq_comm]

lemma piece_eval (h b : ℕ) (P : MP k) (v : ℕ → k) :
    eval v (piece h b P) = (axis h P v).coeff b * v h ^ b := by
  have he : update v h (v h) = v := by
    funext j
    by_cases hj : j=h <;> simp [update,hj]
  rw [piece,selectTerms,map_sum,sum_filter,axis,Polynomial.finsetSum_coeff,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow,eval_monomial,Finsupp.prod]
  simp only [eq_comm (a := b)]
  split
  · next hb =>
    have hp := product_split e h v (v h)
    rw [he,hb] at hp
    rw [hp,mul_assoc]
  · rw [zero_mul]

lemma axis_bound (hh : ∀ e ∈ P.support, e h ≤ n) (v : ℕ → k) :
    (axis h P v).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [Polynomial.natDegree_X_pow]; exact hh _ he)

variable [Infinite k]

lemma axis_forces {e : Exp} (he : e ∈ P.support) :
    ∃ v, (axis h P v).coeff (e h) ≠ 0 := by
  by_contra! heq
  have hz : piece h (e h) P = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [piece_eval,heq v,zero_mul,map_zero]
  have hw := (piece_mem (P := P) (h := h) (b := e h) e).mpr ⟨he,rfl⟩
  rw [hz,support_zero] at hw
  exact notMem_empty _ hw

lemma axis_forces_le (H : ∀ v, (axis h P v).natDegree ≤ n)
    (e : Exp) (he : e ∈ P.support) : e h ≤ n := by
  obtain ⟨v,hv⟩ := axis_forces (h := h) he
  exact (Polynomial.le_natDegree_of_ne_zero hv).trans (H v)

end ABCHeight.WittArc.TopTerm
