import WittEndExtract

/-!
# Leading coefficients of substituted monomials

The chosen coefficient may vanish under specialization. Keeping the
degree as an upper bound makes multiplication work uniformly.
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {k : Type*} [Field k] {m D : ℕ}

/-- A degree upper bound and the coefficient at the bound. -/
def TopAt (P : Polynomial k) (d : ℕ) (c : k) : Prop :=
  P.natDegree ≤ d ∧ P.coeff d = c

theorem TopAt.const (c : k) : TopAt (C c) 0 c := by simp [TopAt]

theorem TopAt.mul {P Q : Polynomial k} {a b : k} {i j : ℕ}
    (h : TopAt P i a) (g : TopAt Q j b) : TopAt (P*Q) (i+j) (a*b) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 g.1), ?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le h.1 g.1, h.2, g.2]

theorem TopAt.pow {P : Polynomial k} {a : k} {i : ℕ}
    (h : TopAt P i a) (j : ℕ) : TopAt (P^j) (i*j) (a^j) := by
  induction j with
  | zero => simp [TopAt]
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ,pow_succ]
    exact ih.mul h

theorem TopAt.prod {ι : Type*} (s : Finset ι) {U : ι → Polynomial k} {v : ι → k}
    {d : ι → ℕ} (h : ∀ i ∈ s, TopAt (U i) (d i) (v i)) :
    TopAt (∏ i ∈ s, U i) (∑ i ∈ s, d i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TopAt]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem TopAt.monomial (c : k) (e : Exp) {U : ℕ → Polynomial k}
    {v : ℕ → k} {d : ℕ → ℕ}
    (h : ∀ j ∈ e.support, TopAt (U j) (d j) (v j)) :
    TopAt (C c * ∏ j ∈ e.support, (U j)^(e j))
      (e.sum fun j l => d j * l) (c * ∏ j ∈ e.support, (v j)^(e j)) := by
  have H := (TopAt.const c).mul
    (TopAt.prod e.support (U := fun j => (U j)^(e j)) (v := fun j => (v j)^(e j))
      (d := fun j => d j * e j) (fun j hj => (h _ hj).pow _))
  rwa [zero_add] at H

/-- Uniform weighted leading coefficient extraction for a finite sum of
monomials. Both the coefficient and the leading values may depend on x.
The actual value at t is the specialization of U(x) at the point t. -/
theorem small_leading_monomials [Infinite k] {ι : Type*} (s : Finset ι)
    (e : ι → Exp) (c : ι → k → k) (d : ℕ → ℕ)
    (U : k → ℕ → Polynomial k) (v : k → ℕ → k)
    (hU : ∀ i ∈ s, ∀ j ∈ (e i).support, ∀ x, TopAt (U x j) (d j) (v x j))
    (hD : ∀ i ∈ s, ((e i).sum fun j l => d j * l) ≤ D)
    (h : ∀ t : k, Small m (fun x =>
      ∑ i ∈ s, c i x * ∏ j ∈ (e i).support, (U x j |>.eval t)^((e i) j))) :
    Small m (fun x =>
      ∑ i ∈ s with ((e i).sum fun j l => d j * l) = D,
        c i x * ∏ j ∈ (e i).support, (v x j)^((e i) j)) := by
  let P (i : ι) (x : k) := C (c i x) * ∏ j ∈ (e i).support, (U x j)^((e i) j)
  let L (i : ι) := (e i).sum fun j l => d j*l
  have htop (i : ι) (hi : i ∈ s) (x : k) :
      TopAt (P i x) (L i) (c i x * ∏ j ∈ (e i).support, (v x j)^((e i) j)) :=
    TopAt.monomial _ _ (fun j hj => hU i hi j hj x)
  have heval (t : k) : Small m (fun x => ∑ i ∈ s, (P i x).eval t) := by
    simpa only [P, eval_mul, eval_C, eval_prod, eval_pow] using h t
  have hh := small_top_sum s L P hD (fun i hi x => (htop i hi x).1) heval
  convert hh using 1
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  exact (htop i (Finset.mem_filter.mp hi).1 x).2.symm

end ABCHeight.WittArc
