import WittBivariate

/-!
# Monomials on the t=0 boundary of the Witt arc

The hth coordinate is pinned at one. The remaining independent
coordinates detect a slice of the polynomial without cancellation.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial WittVector

variable {k : Type*} [Field k] {p h i : ℕ} {P : MP k} {d : Exp}

/-- Weight of all coordinates except coordinate h. -/
def boundaryWt (p h : ℕ) (e : Exp) : ℕ :=
  ∑ j ∈ e.support, if j = h then 0 else p^j * e j

theorem boundary_split (p h : ℕ) (e : Exp) :
    wt p e = p^h * e h + boundaryWt p h e := by
  have H : (∑ j ∈ e.support, if j = h then p^j * e j else 0) = p^h * e h := by
    rw [sum_ite_eq']
    by_cases hz : e h = 0 <;> simp [Finsupp.mem_support_iff,hz]
  unfold boundaryWt wt
  rw [Finsupp.sum,← H,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j=h <;> simp [hj]

theorem top_part_le (p h : ℕ) (d : Exp) : p^h * d h ≤ wt p d := by
  rw [boundary_split p h d]
  exact Nat.le_add_right _ _

def boundaryValue (h : ℕ) (v : ℕ → k) (j : ℕ) : k := if j = h then 1 else v j

def boundaryVector (p h : ℕ) (v : ℕ → k) : WittVector p k :=
  WittVector.mk p fun j => if j = h then 0 else v j

theorem boundaryVector_top (p h : ℕ) (v : ℕ → k) :
    (boundaryVector p h v).coeff h = 0 := by
  simp [boundaryVector]

theorem boundary_product (h : ℕ) (v : ℕ → k) (e : Exp) :
    (∏ j ∈ e.support, v j ^ e j) =
      (v h)^(e h) * ∏ j ∈ e.support, boundaryValue h v j ^ e j := by
  have he (j : ℕ) :
      v j ^ e j = (if j=h then v h ^ e h else 1) * boundaryValue h v j ^ e j := by
    by_cases hj : j=h <;> simp [hj,boundaryValue]
  have hc : (∏ j ∈ e.support, if j=h then v h^e h else 1) = v h^e h := by
    rw [prod_ite_eq']
    by_cases hz : e h = 0 <;> simp [Finsupp.mem_support_iff,hz]
  calc
    _ = ∏ j ∈ e.support, ((if j=h then v h ^ e h else 1) *
        boundaryValue h v j ^ e j) := prod_congr rfl fun j _ => he j
    _ = _ := by rw [prod_mul_distrib,hc]

variable [Fact p.Prime] [CharP k p]

theorem boundary_monomial (v : ℕ → k) (u : k) (e : Exp) (he : Fits (h+1) e) :
    (∏ j ∈ e.support, (L h 0 u (boundaryVector p h v)).coeff j ^ e j) =
      u^(boundaryWt p h e) * ∏ j ∈ e.support, boundaryValue h v j ^ e j := by
  have ht (j : ℕ) (hj : j ∈ e.support) :
      (L h 0 u (boundaryVector p h v)).coeff j ^ e j =
        u^(if j=h then 0 else p^j*e j) * boundaryValue h v j ^ e j := by
    by_cases hje : j = h
    · subst j
      rw [L_zero_top _ _ _ (boundaryVector_top ..)]
      simp [boundaryValue]
    · have hlt : j < h := lt_of_le_of_ne (Nat.le_of_lt_succ (he j hj)) hje
      rw [L_zero_low _ _ _ _ hlt, mul_pow, ← pow_mul]
      simp only [boundaryValue,boundaryVector,coeff_mk,ite_eq_right hje]
  rw [prod_congr rfl ht,prod_mul_distrib,prod_pow_eq_pow_sum]
  rfl

def boundaryPoly (p h : ℕ) (P : MP k) (v : ℕ → k) : Polynomial k :=
  ∑ e ∈ P.support,
    C (P.coeff e * ∏ j ∈ e.support, boundaryValue h v j ^ e j) * X^(boundaryWt p h e)

theorem boundary_eval (hP : ∀ e ∈ P.support, Fits (h+1) e) (v : ℕ → k) (u : k) :
    (boundaryPoly p h P v).eval u =
      MvPolynomial.eval (L h 0 u (boundaryVector p h v)).coeff P := by
  rw [boundaryPoly,eval_finsetSum,MvPolynomial.eval_eq]
  apply sum_congr rfl
  intro e he
  rw [eval_mul,eval_C,eval_pow,eval_X,boundary_monomial v u e (hP e he)]
  ring

end ABCHeight.WittArc
