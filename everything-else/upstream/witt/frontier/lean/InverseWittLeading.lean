import InverseWittCharts

noncomputable section

section
/-! # The polynomial curve lifting the opposite projective direction -/

namespace ABCHeight.InverseWitt

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}

theorem arc_cleared [CommRing k] [CharP k p] (h : ℕ) (b : k) (R : WittVector p k) :
    truncate (h+1) (L h b (b^(h+1)) R *
        (teichmuller p (b * arcA b R ^ h) - verschiebung (arcY h b R))) =
      truncate (h+1) (teichmuller p (b^h * arcA b R) * teichmuller p (b * arcA b R ^ h)) := by
  let T := truncate (p := p) (R := k) (h+1)
  have he : T (arcN h b R * arcD b R) = T (teichmuller p (arcA b R) ^ (h+1)) := by
    rw [arcN_mul_arcD, map_add, map_mul, show T (arcE b R ^ (h+1)) = 0 from
          truncate_pow_zero h _ (arcE_coeff_zero _ _), zero_mul, add_zero]
  have hL : T (L h b (b^(h+1)) R * (teichmuller p b - p)) =
      T (teichmuller p (b^(h+1)) * arcD b R) := by
    rw [L_telescoping, map_sub, show T ((p : WittVector p k) ^ (h+1)) = 0 from
          truncate_ppow h, sub_zero]
    rfl
  rw [arcY, V_drop _ (arcDiff_coeff_zero _ _ _), arcDiff, sub_sub_cancel]
  change T _ = T _
  calc
    _ = T ((L h b (b^(h+1)) R * (teichmuller p b - p)) * arcN h b R) := by
      rw [mul_comm (arcN h b R), mul_assoc]
    _ = T ((teichmuller p (b^(h+1)) * arcD b R) * arcN h b R) := by
      rw [map_mul, hL, ← map_mul]
    _ = T (teichmuller p (b^(h+1)) * teichmuller p (arcA b R) ^ (h+1)) := by
      rw [mul_assoc, mul_comm (arcD b R), map_mul T, he, ← map_mul]
    _ = _ := by
      rw [← map_pow, ← map_mul, ← map_mul]
      congr 2
      ring

variable [Field k] [CharP k p]

theorem arc_cancel (h : ℕ) (g a : k) (U Y : WittVector p k) (hg : g ≠ 0)
    (hc : truncate (h+1) (U * (teichmuller p g - verschiebung Y)) =
      truncate (h+1) (teichmuller p a * teichmuller p g)) :
    truncate (h+1) U =
      truncate (h+1) (teichmuller p a * B (teichmuller p ((g^p)⁻¹) * Y)) := by
  let W := teichmuller p ((g^p)⁻¹) * Y
  have hv : teichmuller p g * verschiebung W = verschiebung Y := by
    rw [teich_mul_V, show W = teichmuller p ((g^p)⁻¹) * Y from rfl, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hg), map_one, one_mul]
  have hi : teichmuller p g * teichmuller p g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have hi' : (teichmuller p g - verschiebung Y) * (teichmuller p g⁻¹ * B W) = 1 := by
    rw [← hv]
    calc
      _ = (teichmuller p g * teichmuller p g⁻¹) * ((1 - verschiebung W) * B W) := by
        ring
      _ = 1 := by rw [hi, mul_B, one_mul]
  have eq := congrArg (fun Z : TruncatedWittVector p (h+1) k =>
      Z * truncate (h+1) (teichmuller p g⁻¹ * B W)) hc
  change truncate _ _ * truncate _ _ = truncate _ _ * truncate _ _ at eq
  rw [← map_mul, ← map_mul, mul_assoc U, hi', mul_one, mul_assoc (teichmuller p a),
      ← mul_assoc (teichmuller p g), hi, one_mul] at eq
  exact eq

theorem arc_at (h : ℕ) (b : k) (R : WittVector p k) (hb : b ≠ 0)
    (hg : arcA b R ^ h ≠ 0) (j : ℕ) (hj : j ≤ h) :
    (L h b (b^(h+1)) R).coeff j =
      (teichmuller p (b^h * arcA b R) *
       B (teichmuller p (((b * arcA b R ^ h)^p)⁻¹) * arcY h b R)).coeff j := by
  let i : Fin (h+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact congrArg (fun Z : TruncatedWittVector p (h+1) k => Z.coeff i)
    (arc_cancel h _ _ _ _ (mul_ne_zero hb hg) (arc_cleared h b R))

open Polynomial

/-- A projective family with polynomial coefficients and the prescribed special fiber. -/
theorem curve (h : ℕ) (R : WittVector p k) :
    ∃ (a g : Polynomial k) (Y : WittVector p (Polynomial k)),
      a.eval 0 = 1 ∧ g.eval 0 = 1 ∧
      WittVector.map (evalRingHom 0) Y = WittVector.frobenius (B (WittVector.frobenius R)) ∧
      ∀ b : k, b ≠ 0 → g.eval b ≠ 0 → a.eval b ≠ 0 →
        ∀ j ≤ h, (L h b (b^(h+1)) R).coeff j =
          (teichmuller p (b^h * a.eval b) *
            B (teichmuller p (((b * g.eval b)^p)⁻¹) *
              WittVector.map (evalRingHom b) Y)).coeff j := by
  let R' := WittVector.map (C : k →+* Polynomial k) R
  let a := arcA X R'
  let Y := arcY h X R'
  have ha (b : k) : a.eval b = arcA b R := by
    simp only [a, arcA, R', map_coeff, eval_add, eval_one, eval_mul, eval_X, eval_C]
  have hY (b : k) : WittVector.map (evalRingHom b) Y = arcY h b R := by
    have hr : WittVector.map (evalRingHom b) R' = R := by
      ext j
      rw [map_coeff, show R' = WittVector.map (C : k →+* Polynomial k) R from rfl, map_coeff]
      exact eval_C
    rw [show Y = arcY h X R' from rfl, arcY_map, hr]
    exact congrArg (fun c => arcY h c R) eval_X
  refine ⟨a, a^h, Y, ?_, ?_, ?_, ?_⟩
  · rw [ha, arcA_zero]
  · rw [eval_pow, ha, arcA_zero, one_pow]
  · rw [hY, arcY_zero]
  · intro b hb hg _ j hj
    rw [eval_pow, ha] at hg
    rw [eval_pow, ha, hY]
    exact arc_at h b R hb hg j hj

end ABCHeight.InverseWitt
end

section
/-! # The initial coefficient on the projective curve -/

namespace ABCHeight.InverseWitt

/-- Select the terms attaining index D at x-degree i. -/
def initial {k : Type*} [Field k] (p D i : ℕ) (f : MP k) : MP k :=
  selectTerms f (f.support.filter fun e => Index p i e = D)

/-- The special fiber of the reciprocal chart after Teichmüller scaling. -/
def profileFun {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (P : MP k) (R : WittVector p k) (z : k) : k :=
  MvPolynomial.eval
    (WittVector.frobenius (B (WittVector.frobenius (WittVector.teichmuller p z * R)))).coeff P

end ABCHeight.InverseWitt
end

section
/-!
# The polynomial identity on the projective curve

Use a common bound `D` on all indices. Clearing the two denominators costs
`t ^ D` and a unit. The equality at zero extracts precisely the index-D
terms in the selected layer.
-/

open Finset Polynomial
namespace ABCHeight.InverseWitt

variable {k : Type*} [Field k] {p : ℕ}

private lemma exponents (D i h v : ℕ) (hv : i+v ≤ D) {b g a c : k}
    (hb : b ≠ 0) (hg : g ≠ 0) :
    b^D * ((b^h * a)^i * (c * ((b*g)⁻¹)^v) * g^D) =
      b^((h+1)*i) * (a^i * (c * b^(D-(i+v)) * g^(D-v))) := by
  have eqb : b^(D+i*h) = b^((h+1)*i) * b^(D-(i+v)) * b^v := by
    rw [← pow_add, ← pow_add]
    congr 1
    rw [add_mul, one_mul, mul_comm h i]
    omega
  have eqg : g^D = g^(D-v)*g^v := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have he : (b^v * g^v) * ((b*g)⁻¹)^v = 1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ (mul_ne_zero hb hg), one_pow]
  calc
    _ = a^i * c * b^(D+i*h) * g^D * ((b*g)⁻¹)^v := by
      rw [mul_pow (b^h), ← pow_mul, mul_comm h i, pow_add]; ring
    _ = _ := by
      rw [eqb, eqg]
      conv_rhs => rw [← mul_one (b ^ ((h+1)*i) * _), ← he]
      ring

def residual (p D i : ℕ) (f : MP k) (g : k[X]) (Y : ℕ → k[X]) : k[X] :=
  ∑ e ∈ f.support, C (f.coeff e) * (∏ j ∈ e.support, Y j ^ e j) *
    X^(D-Index p i e) * g^(D-p*wt p e)

theorem residual_zero {D i : ℕ} (f : MP k) (g : k[X]) (Y : ℕ → k[X])
    (hd : ∀ e ∈ f.support, Index p i e ≤ D) (hg : g.eval 0 = 1) :
    (residual p D i f g Y).eval 0 =
      MvPolynomial.eval (fun j => (Y j).eval 0) (initial p D i f) := by
  classical
  rw [residual, eval_finsetSum, initial, selectTerms, map_sum, sum_filter]
  refine sum_congr rfl fun e he => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod, eval_mul, eval_pow, hg, one_pow, mul_one,
    eval_mul, eval_pow, eval_X, eval_mul, eval_C]
  rw [show (∏ j ∈ e.support, Y j ^ e j).eval 0 = ∏ j ∈ e.support, (Y j).eval 0 ^ e j from
    by change evalRingHom 0 _ = _; rw [map_prod]; exact prod_congr rfl fun j _ => map_pow _ _ _]
  split
  next h => rw [h, Nat.sub_self, pow_zero, mul_one]
  next h => rw [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne (hd e he) h)).ne', mul_zero]

variable [Fact p.Prime] [CharP k p]

private theorem eval_scale_single (e : Exp) (W : WittVector p k) (b : k) :
    (∏ j ∈ e.support,
      (WittVector.teichmuller p ((b^p)⁻¹) * W).coeff j ^ e j) =
    (∏ j ∈ e.support, W.coeff j ^ e j) * (b⁻¹)^(p*wt p e) := by
  simp_rw [scale_coeff, mul_pow, ← pow_mul]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_comm, wt, Finsupp.sum, pow_mul]
  simp only [inv_pow]

theorem residual_eval {D i : ℕ} (h : ℕ) (f : MP k) (g a : k[X])
    (Y : WittVector p k[X]) (hd : ∀ e ∈ f.support, Index p i e ≤ D)
    {b : k} (hb : b ≠ 0) (hg : g.eval b ≠ 0) :
    b^D * ((b^h * a.eval b)^i *
      MvPolynomial.eval (WittVector.teichmuller p (((b * g.eval b)^p)⁻¹) *
        WittVector.map (evalRingHom b) Y).coeff f * g.eval b ^ D) =
      b^((h+1)*i) * (a.eval b ^ i * (residual p D i f g Y.coeff).eval b) := by
  rw [MvPolynomial.eval_eq, residual, eval_finsetSum]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [eval_scale_single, ← mul_assoc (f.coeff e), eval_mul, eval_pow, eval_mul, eval_pow,
    eval_X, eval_mul, eval_C]
  rw [show (∏ j ∈ e.support, Y.coeff j ^ e j).eval b =
      ∏ j ∈ e.support, (WittVector.map (evalRingHom b) Y).coeff j ^ e j from by
    change evalRingHom b _ = _
    rw [map_prod]
    exact prod_congr rfl fun j _ => map_pow _ _ _]
  exact exponents D i h (p * wt p e) (hd e he) hb hg

/-- The selected terms are the special fiber of the cleared polynomial. -/
theorem curve_order [Infinite k] {h i D : ℕ} {Q : MP k}
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ D)
    (R : WittVector p k) (z : k) :
    AtOrder D ((h+1)*i) (along (plane h (layer p Q i) R) (h+1) z)
      (profileFun p (initial p D i (chart p h Q i)) R z) := by
  let f := chart p h Q i
  let Z := WittVector.teichmuller p z * R
  obtain ⟨a, g, Y, ha, hg, hy, hx⟩ := curve h Z
  let P := a^i * residual p D i f g Y.coeff
  have hp0 : P.eval 0 = profileFun p (initial p D i f) R z := by
    unfold P
    rw [eval_mul, eval_pow, ha, one_pow, one_mul, residual_zero f g Y.coeff hd hg]
    unfold profileFun
    rw [show WittVector.frobenius
          (B (WittVector.frobenius (WittVector.teichmuller p z * R))) =
          WittVector.map (evalRingHom 0) Y from hy.symm]
    rfl
  change AtOrder _ _ _ (profileFun p (initial p D i f) R z)
  rw [← hp0]
  refine atOrder_of_eq (G := g^D) (by rw [eval_pow, hg, one_pow]) ?_
  apply eq_on_chart ha hg
  intro b hb hgb hab
  unfold P
  rw [eval_mul, eval_pow, eval_X, eval_mul, eval_pow, eval_mul, eval_pow,
    eval_X, eval_mul, eval_pow, along_eval]
  have hL : L h b (b^(h+1)*z) R = L h b (b^(h+1)) Z := by
    unfold L Z
    rw [map_mul, mul_assoc]
  have hs : ∀ e ∈ (layer p Q i).support, Fits (h+1) e :=
    fun e he => hQ e ((mem_layer _ _ _ _).mp he).1
  rw [hL, eval_same hs (fun j hj => hx b hb hgb hab j (Nat.le_of_lt_succ hj)),
    layer_scale, ← chart_eval hQ]
  exact residual_eval h f g a Y hd hb hgb

end ABCHeight.InverseWitt
end

section
/-!
# Coefficient extraction under a uniform polynomial degree bound
-/

namespace ABCHeight.InverseWitt

open Polynomial

variable {k : Type*} [Field k] {m D : ℕ}

/-- The function is represented by a polynomial of degree at most m. -/
def Small (m : ℕ) (g : k → k) : Prop :=
  ∃ P : Polynomial k, P.natDegree ≤ m ∧ ∀ x, P.eval x = g x

/-- If the t-polynomials P(x,t) have degree at most D and every section
at fixed t has x-degree at most m, then the t^D coefficient has the
same x-degree bound. No polynomial hypothesis in the pair is needed. -/
theorem small_top [Infinite k] (P : k → Polynomial k)
    (hdeg : ∀ x, (P x).natDegree ≤ D)
    (h : ∀ t : k, Small m (fun x => (P x).eval t)) :
    Small m (fun x => (P x).coeff D) := by
  classical
  obtain ⟨s,_,hs⟩ := (Set.infinite_univ : (Set.univ : Set k).Infinite).exists_subset_card_eq (D+1)
  unfold Small at h
  choose Q hQ he using h
  let c (t : k) := (∏ u ∈ s.erase t, (t-u))⁻¹
  refine ⟨∑ t ∈ s, C (c t) * Q t, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_C_mul_le _ _).trans (hQ t)
  intro x
  have hd : (P x).degree < (s.card : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [hs]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hdeg x))
  have hi : Set.InjOn (fun t : k => t) s := Set.injOn_id _
  have H := Lagrange.coeff_eq_sum hi hd
  rw [hs,Nat.add_sub_cancel] at H
  dsimp only
  rw [H, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro t _
  rw [eval_mul, eval_C, he, div_eq_mul_inv, mul_comm]

/-- Isolate the maximal indices before evaluating the remaining sum.
Each summand can have its own degree bound. -/
theorem small_top_sum [Infinite k] {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (P : ι → k → Polynomial k)
    (hD : ∀ i ∈ s, d i ≤ D)
    (hdeg : ∀ i ∈ s, ∀ x, (P i x).natDegree ≤ d i)
    (h : ∀ t : k, Small m (fun x => ∑ i ∈ s, (P i x).eval t)) :
    Small m (fun x => ∑ i ∈ s with d i = D, (P i x).coeff (d i)) := by
  have hs : Small m (fun x => (∑ i ∈ s, P i x).coeff D) := by
    apply small_top (fun x => ∑ i ∈ s, P i x)
    · intro x
      exact natDegree_sum_le_of_forall_le s _ (fun i hi => (hdeg i hi x).trans (hD _ hi))
    · intro t
      simpa only [eval_finsetSum] using h t
  convert hs using 1
  funext x
  rw [finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split
  · next he => rw [he]
  · next he =>
    exact (coeff_eq_zero_of_natDegree_lt
      ((hdeg i hi x).trans_lt (lt_of_le_of_ne (hD i hi) he))).symm

end ABCHeight.InverseWitt
end

section
/-!
# Leading coefficients of substituted monomials

The chosen coefficient may vanish under specialization. Keeping the
degree as an upper bound makes multiplication work uniformly.
-/

namespace ABCHeight.InverseWitt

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

end ABCHeight.InverseWitt
end

section
/-!
# Leading coefficients along a fast-growing Witt-coordinate substitution
-/

namespace ABCHeight.InverseWitt

open Polynomial WittVector Filter

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {N j : ℕ}

/-- An integer polynomial of total degree D evaluated at polynomials of
degree at most B has degree at most BD. -/
theorem end_subst_degree {σ : Type*} (P : MvPolynomial σ ℤ)
    (u : σ → Polynomial k) {B : ℕ} (h : ∀ i, (u i).natDegree ≤ B) :
    (MvPolynomial.aeval u P).natDegree ≤ B * P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro e he
  refine natDegree_mul_le.trans ?_
  have hC : (algebraMap ℤ (Polynomial k) (P.coeff e)).natDegree = 0 := by
    rw [show algebraMap ℤ (Polynomial k) = Int.castRingHom _ from RingHom.ext_int ..]
    exact natDegree_intCast _
  rw [hC,zero_add]
  refine (natDegree_prod_le ..).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left B (MvPolynomial.le_totalDegree he))
  rw [Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [natDegree_pow,mul_comm]
  exact Nat.mul_le_mul_right _ (h i)

def tailPower (N j : ℕ) : ℕ := if j = 0 then 0 else N^j

def endAxis (p N : ℕ) (k : Type*) [Field k] : WittVector p (Polynomial k) :=
  WittVector.mk p fun j => X^(tailPower N j)

def endShift (p : ℕ) [Fact p.Prime] (N : ℕ) (x : k) (j : ℕ) : Polynomial k :=
  (endAxis p N k + teichmuller p (C (x^p))).coeff j

def endLead (p : ℕ) (x : k) (j : ℕ) : k := if j = 0 then 1+x^p else 1

theorem endShift_eval (x t : k) (j : ℕ) :
    (endShift p N x j).eval t =
      (WittVector.map (evalRingHom t) (endAxis p N k) + teichmuller p (x^p)).coeff j := by
  have hh := WittVector.map_coeff (evalRingHom t)
    (endAxis p N k + teichmuller p (C (x^p))) j
  rw [map_add,map_teichmuller,coe_evalRingHom,eval_C] at hh
  exact hh.symm

omit [Fact p.Prime] in
theorem end_init_bound (hN : 0 < N) (j i : ℕ) :
    ((WittVector.init (j+1) (endAxis p N k)).coeff i).natDegree ≤ N^j := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, endAxis]
  split
  · next hi =>
    rw [natDegree_X_pow, tailPower]
    split
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_right hN (Nat.le_of_lt_succ hi)
  · simp

theorem end_lower_degree (hN : (wittAdd p (j+1)).totalDegree < N) (x : k) :
    ((WittVector.init (j+1) (endAxis p N k) + teichmuller p (C (x^p))).coeff
      (j+1)).natDegree < N^(j+1) := by
  have hn : 0 < N := by omega
  rw [WittVector.add_coeff, peval, pow_succ]
  refine lt_of_le_of_lt (end_subst_degree _ _ (B := N^j) ?_)
    (Nat.mul_lt_mul_of_pos_left hN (pow_pos hn _))
  rintro ⟨b,i⟩
  fin_cases b
  · exact end_init_bound hn j i
  · change ((teichmuller p (C (x^p))).coeff i).natDegree ≤ _
    cases i with
    | zero => rw [teichmuller_coeff_zero, natDegree_C]; exact Nat.zero_le _
    | succ i =>
      rw [teichmuller_coeff_pos _ _ _ (Nat.succ_pos _)]
      simp

theorem endShift_top (hN : (wittAdd p j).totalDegree < N) (x : k) :
    TopAt (endShift p N x j) (tailPower N j) (endLead p x j) := by
  cases j with
  | zero =>
    rw [endShift,WittVector.add_coeff_zero,teichmuller_coeff_zero]
    simp only [endAxis,WittVector.coeff_mk,tailPower,endLead,ite_true,pow_zero]
    rw [← C_1,← C_add]
    exact TopAt.const _
  | succ j =>
    let W := endAxis p N k
    let V := WittVector.init (j+1) W
    let Y := teichmuller p (C (x^p))
    have hh := add_coeff_diff W V Y (j+1) (by
      intro i hi
      simp only [V,WittVector.init,WittVector.select,WittVector.coeff_mk,ite_eq_left hi])
    have hv : V.coeff (j+1) = 0 := by
      simp [V,WittVector.init,WittVector.select,WittVector.coeff_mk]
    have hw : W.coeff (j+1) = X^(N^(j+1)) := by simp [W,endAxis,tailPower]
    rw [hv,sub_zero,hw] at hh
    have hu := sub_eq_iff_eq_add.mp hh
    have hd : ((V+Y).coeff (j+1)).natDegree < N^(j+1) := end_lower_degree hN x
    change TopAt ((W+Y).coeff (j+1)) _ _
    rw [hu]
    simp only [tailPower,endLead,Nat.succ_ne_zero,ite_false]
    constructor
    · exact natDegree_add_le_of_degree_le (natDegree_X_pow _).le hd.le
    · rw [coeff_add,coeff_eq_zero_of_natDegree_lt hd,coeff_X_pow]
      simp

end ABCHeight.InverseWitt
end

section
/-! # The initial coefficient on a family with separated coordinate degrees -/

namespace ABCHeight.InverseWitt

open Polynomial WittVector

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {j N : ℕ}

/-- The degree estimate for substitution in a multivariate polynomial. -/
theorem arc_subst_degree (P : MP k) (v : ℕ → Polynomial k) {b : ℕ}
    (h : ∀ i, (v i).natDegree ≤ b) :
    (MvPolynomial.eval₂Hom C v P).natDegree ≤ b * P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro e he
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le ..).trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left b (MvPolynomial.le_totalDegree he))
  rw [Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [natDegree_pow, mul_comm]
  exact Nat.mul_le_mul_right _ (h i)

/-- The universal jth coefficient of B. -/
def universalB (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (j : ℕ) : MP k :=
  (B (WittVector.mk p MvPolynomial.X : WittVector p (MP k))).coeff j

theorem universalB_eval (W : WittVector p (Polynomial k)) (j : ℕ) :
    MvPolynomial.eval₂Hom C W.coeff (universalB p k j) = (B W).coeff j := by
  rw [universalB, ← WittVector.map_coeff, B_map]
  have hw : WittVector.map (MvPolynomial.eval₂Hom C W.coeff)
      (WittVector.mk p MvPolynomial.X : WittVector p (MP k)) = W := by
    ext1 i
    exact MvPolynomial.eval₂Hom_X' C W.coeff i
  rw [hw]

def arcAxis (p : ℕ) [Fact p.Prime] [CharP k p] (N : ℕ) (z : k) :
    WittVector p (Polynomial k) :=
  WittVector.frobenius (teichmuller p (C z) * drop (endAxis p N k))

def arcPoly (p : ℕ) [Fact p.Prime] [CharP k p] (N : ℕ) (z : k) (j : ℕ) :
    Polynomial k :=
  (WittVector.frobenius (B (arcAxis p N z))).coeff j

theorem arcPoly_eval (z t : k) (j : ℕ) :
    (arcPoly p N z j).eval t =
      (WittVector.frobenius (B (WittVector.frobenius (teichmuller p z *
        WittVector.map (evalRingHom t) (drop (endAxis p N k)))))).coeff j := by
  rw [arcPoly, ← coe_evalRingHom, ← WittVector.map_coeff, F_map, B_map, arcAxis, F_map,
    map_mul, map_teichmuller, coe_evalRingHom, eval_C]

theorem arcAxis_coeff (z : k) (j : ℕ) :
    (arcAxis p N z).coeff j = (C (z^(p^j)) * X^(N^(j+1)))^p := by
  rw [arcAxis, coeff_frobenius_charP, scale_coeff, map_pow, drop_coeff]
  simp only [endAxis, WittVector.coeff_mk, tailPower, Nat.succ_ne_zero, ite_false]

theorem arcAxis_top (z : k) (j : ℕ) :
    TopAt ((arcAxis p N z).coeff j) (p * N^(j+1)) (z ^ (p^(j+1))) := by
  have ht : TopAt (C (z^(p^j)) * X^(N^(j+1))) (N^(j+1)) (z^(p^j)) := by
    refine ⟨(natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le, ?_⟩
    rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  rw [arcAxis_coeff, Nat.mul_comm p, pow_succ p, pow_mul]
  exact ht.pow p

theorem arcAxis_lower (hN : (universalB p k (j+1)).totalDegree < N) (z : k) :
    ((B (WittVector.init j (arcAxis p N z))).coeff (j+1)).natDegree < p * N^(j+1) := by
  have hn : 0 < N := by omega
  rw [← universalB_eval, pow_succ, ← mul_assoc]
  refine lt_of_le_of_lt (arc_subst_degree _ _ (b := p * N^j) ?_)
    (Nat.mul_lt_mul_of_pos_left hN (Nat.mul_pos hp.out.pos (pow_pos hn _)))
  intro i
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split
  · next hi =>
    exact (arcAxis_top z i).1.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hn hi))
  · simp

theorem arcPoly_top (hN : (universalB p k j).totalDegree < N) (z : k) :
    TopAt (arcPoly p N z j) (p^2 * tailPower N j) (z ^ (p * tailPower p j)) := by
  cases j with
  | zero =>
    simp [arcPoly, coeff_frobenius_charP, B_zero, tailPower, TopAt]
  | succ j =>
    let W := arcAxis p N z
    let V := WittVector.init j W
    have hh := B_coeff_diff W V j (by
      intro i hi
      simp only [V, WittVector.init, WittVector.select, WittVector.coeff_mk, ite_eq_left hi])
    have hv : V.coeff j = 0 := by
      simp [V, WittVector.init, WittVector.select, WittVector.coeff_mk]
    rw [hv, sub_zero] at hh
    have hg : TopAt (W.coeff j) (p*N^(j+1)) (z ^ p^(j+1)) := arcAxis_top z j
    have hd := arcAxis_lower hN z
    have hb : TopAt ((B W).coeff (j+1)) (p*N^(j+1)) (z ^ p^(j+1)) := by
      rw [sub_eq_iff_eq_add.mp hh]
      refine ⟨natDegree_add_le_of_degree_le hg.1 hd.le, ?_⟩
      rw [coeff_add, hg.2, coeff_eq_zero_of_natDegree_lt hd, add_zero]
    rw [arcPoly, coeff_frobenius_charP]
    simp only [tailPower, Nat.succ_ne_zero, ite_false]
    convert hb.pow p using 1
    · ring
    · rw [← pow_mul, mul_comm]

end ABCHeight.InverseWitt
end

section
/-!
# First coefficient extraction by Teichmüller scaling
-/

namespace ABCHeight.InverseWitt

open Polynomial WittVector

abbrev EndTerm := (_ : ℕ) × Exp

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {m N i : ℕ} {d : Exp}

def endTerms (I : Finset ℕ) (f : ℕ → MP k) : Finset EndTerm :=
  I.sigma fun i => (f i).support

@[simp] theorem mem_endTerms {u : EndTerm} : u ∈ endTerms I f ↔ Active I f u.1 u.2 :=
  Finset.mem_sigma

def endValue (p : ℕ) [Fact p.Prime] (f : ℕ → MP k) (W : WittVector p k)
    (u : EndTerm) (x : k) : k :=
  x^u.1 * (f u.1).coeff u.2 *
    ∏ j ∈ u.2.support, (W + teichmuller p (x^p)).coeff j ^ u.2 j

theorem end_scale_product (s : k) (V : WittVector p k) (d : Exp) :
    (∏ j ∈ d.support, (teichmuller p s * V).coeff j ^ d j) =
      s^(wt p d) * ∏ j ∈ d.support, V.coeff j ^ d j := by
  simp only [scale_coeff, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp_rw [← pow_mul]
  exact Finset.prod_pow_eq_pow_sum d.support _ _

theorem end_scaled (W : WittVector p k) (f : ℕ → MP k) (I : Finset ℕ) (s x : k) :
    (∑ r ∈ I, (s*x)^r * MvPolynomial.eval
      (teichmuller p (s^p) * W + teichmuller p ((s*x)^p)).coeff (f r)) =
      ∑ u ∈ endTerms I f, s^(Index p u.1 u.2) * endValue p f W u x := by
  have hw : teichmuller p (s^p) * W + teichmuller p ((s*x)^p) =
      teichmuller p (s^p) * (W + teichmuller p (x^p)) := by
    rw [mul_pow,map_mul,mul_add]
  rw [endTerms,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [hw, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [end_scale_product]
  simp only [endValue, Index, pow_add, pow_mul, mul_pow]
  ring

theorem Opposite.scaled (hm : Opposite p I f m) (W : WittVector p k) (s : k) :
    Small m (fun x => ∑ u ∈ endTerms I f,
      s^(Index p u.1 u.2) * endValue p f W u x) := by
  obtain ⟨P,hP,hval⟩ := hm (teichmuller p (s^p) * W)
  refine ⟨P.comp (C s * X),?_,fun x => ?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul_right _ hP).trans
      ((Nat.mul_le_mul_left m ((natDegree_C_mul_le s X).trans natDegree_X_le)).trans
        (by simp))
  rw [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,hval,end_scaled]

def endMax (p : ℕ) (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) :=
  (endTerms I f).filter fun u => Index p u.1 u.2 = Index p i d

theorem Leading.max_value [Infinite k] (hl : Leading p N I f i d) (hm : Opposite p I f m)
    (W : WittVector p k) : Small m (fun x => ∑ u ∈ endMax p I f i d, endValue p f W u x) := by
  let L (u : EndTerm) := Index p u.1 u.2
  let P (u : EndTerm) (x : k) := monomial (L u) (endValue p f W u x)
  have hD (u : EndTerm) (hu : u ∈ endTerms I f) : L u ≤ Index p i d :=
    (hl.2 _ _ (mem_endTerms.mp hu)).1
  have hdeg (u : EndTerm) (_ : u ∈ endTerms I f) (x : k) : (P u x).natDegree ≤ L u :=
    natDegree_monomial_le _
  have heval (s : k) : Small m (fun x => ∑ u ∈ endTerms I f, (P u x).eval s) := by
    simpa only [P,L,eval_monomial,mul_comm] using hm.scaled W s
  simpa only [P,L,coeff_monomial,ite_true,endMax] using
    small_top_sum _ _ _ hD hdeg heval

end ABCHeight.InverseWitt
end

section
/-!
# Second coefficient extraction by the ordinary coordinates above zero
-/

namespace ABCHeight.InverseWitt

open Polynomial WittVector Filter

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {I : Finset ℕ}
    {f : ℕ → MP k} {m N i : ℕ} {d : Exp}

def endSize (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (f : ℕ → MP k) (N : ℕ) : Prop :=
  ∀ u ∈ endTerms I f, ∀ j ∈ u.2.support, (wittAdd p j).totalDegree < N

theorem endSize_eventually (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (f : ℕ → MP k) :
    ∀ᶠ N in atTop, endSize p I f N := by
  unfold endSize
  exact (eventually_all_finset _).mpr fun _ _ =>
    (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _

def endFace (p N : ℕ) (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) :=
  (endMax p I f i d).filter fun u => tailWt N u.2 = tailWt N d

omit [Fact p.Prime] in
theorem endFace_mem {u : EndTerm} :
    u ∈ endFace p N I f i d ↔
      (Active I f u.1 u.2 ∧ Index p u.1 u.2 = Index p i d) ∧ tailWt N u.2 = tailWt N d := by
  simp only [endFace,endMax,Finset.mem_filter,mem_endTerms]

theorem tailPower_sum (N : ℕ) (d : Exp) :
    (d.sum fun j l => tailPower N j * l) = tailWt N d := by
  simp only [tailWt,Finsupp.sum,tailPower,ite_mul,zero_mul]

omit [Fact p.Prime] in
theorem endLead_prod (x : k) (d : Exp) :
    (∏ j ∈ d.support, endLead p x j ^ d j) = (1+x^p)^(d 0) := by
  rw [Finset.prod_eq_single 0]
  · simp [endLead]
  · intro j _ hj
    simp [endLead,hj]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

theorem Leading.axis_value [Infinite k] [CharP k p] (hl : Leading p N I f i d)
    (hm : Opposite p I f m) (hN : endSize p I f N) :
    Small m (fun x => ∑ u ∈ endFace p N I f i d,
      x^u.1 * (f u.1).coeff u.2 * (1+x^p)^(u.2 0)) := by
  let s := endMax p I f i d
  let c (u : EndTerm) (x : k) := x^u.1 * (f u.1).coeff u.2
  have hU (u : EndTerm) (hu : u ∈ s) (j : ℕ) (hj : j ∈ u.2.support) (x : k) :
      TopAt (endShift p N x j) (tailPower N j) (endLead p x j) :=
    endShift_top (hN u (Finset.mem_filter.mp hu).1 j hj) x
  have hD (u : EndTerm) (hu : u ∈ s) :
      (u.2.sum fun j l => tailPower N j * l) ≤ tailWt N d := by
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    rw [tailPower_sum]
    exact ((hl.2 _ _ (mem_endTerms.mp hu)).2 he).1
  have heval (t : k) : Small m (fun x =>
      ∑ u ∈ s, c u x * ∏ j ∈ u.2.support, (endShift p N x j).eval t ^ u.2 j) := by
    simp only [endShift_eval]
    exact hl.max_value hm (WittVector.map (evalRingHom t) (endAxis p N k))
  have hs := small_leading_monomials s (fun u => u.2) c (tailPower N)
    (endShift p N) (endLead p) hU hD heval
  simpa only [s,c,tailPower_sum,endFace,endLead_prod] using hs

end ABCHeight.InverseWitt
end

section
/-!
# The polynomial left after the two coefficient extractions

The least x-exponent on the selected face occurs exactly once. Every
term is divisible by the same powers of X and X+1, so their product
divides this nonzero polynomial.
-/

namespace ABCHeight.InverseWitt

open Polynomial

variable {k : Type*} [Field k] {p : ℕ} {I : Finset ℕ}
    {f : ℕ → MP k} {n m N i : ℕ} {d : Exp}

theorem end_wt_split (p : ℕ) (d : Exp) : wt p d = d 0 + tailWt p d := by
  have h : (∑ j ∈ d.support, if j = 0 then d j else 0) = d 0 := by
    rw [Finset.sum_ite_eq']
    by_cases hz : d 0 = 0 <;> simp [Finsupp.mem_support_iff,hz]
  unfold wt tailWt
  rw [Finsupp.sum,Finsupp.sum,← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0 <;> simp [hj]

theorem end_tail_eq {e : Exp} (h : ∀ j, 0 < j → e j = d j) (p : ℕ) :
    tailWt p e = tailWt p d := by
  unfold tailWt
  rw [Finsupp.sum_of_support_subset e (Finset.subset_union_left (s₂ := d.support)) _
      (by intros; simp),
    Finsupp.sum_of_support_subset d (Finset.subset_union_right (s₁ := e.support)) _
      (by intros; simp)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj]
  · rw [h j (Nat.pos_of_ne_zero hj)]

theorem Leading.endFace_data (hl : Leading p N I f i d) {u : EndTerm}
    (hu : u ∈ endFace p N I f i d) :
    i ≤ u.1 ∧ tailWt p u.2 = tailWt p d ∧
    Index p i d = u.1 + p * (u.2 0) + p * tailWt p d := by
  obtain ⟨⟨ha,hI⟩,ht⟩ := endFace_mem.mp hu
  obtain ⟨he,hi⟩ := ((hl.2 _ _ ha).2 hI).2 ht
  have hP := end_tail_eq he p
  refine ⟨hi,hP,?_⟩
  rw [← hI,Index,end_wt_split,hP,mul_add,add_assoc]

variable [Fact p.Prime]

theorem Leading.endFace_unique (hl : Leading p N I f i d) {u : EndTerm}
    (hu : u ∈ endFace p N I f i d) (hi : u.1 = i) : u = ⟨i,d⟩ := by
  rcases u with ⟨r,e⟩
  change r = i at hi
  subst r
  obtain ⟨⟨ha,hI⟩,ht⟩ := endFace_mem.mp hu
  have he : ∀ j, 0 < j → e j = d j := (((hl.2 _ _ ha).2 hI).2 ht).1
  have h0 : e 0 = d 0 := by
    have hh : i + p * wt p e = i + p * wt p d := hI
    have hw := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_left_cancel hh)
    rw [end_wt_split,end_wt_split,end_tail_eq he] at hw
    exact Nat.add_right_cancel hw
  have heq : e = d := by
    ext j
    cases j with
    | zero => exact h0
    | succ j => exact he _ (Nat.succ_pos j)
  rw [heq]

def endPoly (p N : ℕ) (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) : Polynomial k :=
  ∑ u ∈ endFace p N I f i d, X^u.1 * (C ((f u.1).coeff u.2) * (1+X^p)^(u.2 0))

theorem Leading.endPoly_coeff (hl : Leading p N I f i d) :
    (endPoly p N I f i d).coeff i = (f i).coeff d := by
  have hi : (⟨i,d⟩ : EndTerm) ∈ endFace p N I f i d :=
    endFace_mem.mpr ⟨⟨hl.1,rfl⟩,rfl⟩
  rw [endPoly,finsetSum_coeff,Finset.sum_eq_single_of_mem _ hi]
  · dsimp only
    rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    simp [zero_pow (Fact.out : p.Prime).pos.ne']
  · intro u hu hne
    have hlt : i < u.1 := lt_of_le_of_ne (hl.endFace_data hu).1
      (fun he => hne (hl.endFace_unique hu he.symm))
    rw [coeff_X_pow_mul',ite_eq_right (not_le_of_gt hlt)]

theorem Leading.endPoly_ne (hl : Leading p N I f i d) : endPoly p N I f i d ≠ 0 := by
  intro hz
  have h := hl.endPoly_coeff
  rw [hz,coeff_zero] at h
  exact MvPolynomial.mem_support_iff.mp hl.1.2 h.symm

theorem Leading.endPoly_upper [Infinite k] [CharP k p] (hl : Leading p N I f i d)
    (hm : Opposite p I f m) (hN : endSize p I f N) :
    (endPoly p N I f i d).natDegree ≤ m := by
  obtain ⟨P,hP,hval⟩ := hl.axis_value hm hN
  have he : endPoly p N I f i d = P := by
    apply Polynomial.funext
    intro x
    rw [endPoly,eval_finsetSum,hval]
    apply Finset.sum_congr rfl
    intro u _
    simp only [eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_one,mul_assoc]
  rwa [he]

end ABCHeight.InverseWitt
end

section
/-! # Reading off a single coefficient at the two simultaneous leading degrees -/

namespace ABCHeight.InverseWitt

open Polynomial Filter

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {N i m : ℕ} {d : Exp}

def tailSize (p : ℕ) [Fact p.Prime] [CharP k p] (I : Finset ℕ) (f : ℕ → MP k)
    (N : ℕ) : Prop :=
  ∀ i ∈ I, ∀ e ∈ (f i).support, ∀ j ∈ e.support, (universalB p k j).totalDegree < N

theorem tailSize_eventually (p : ℕ) [Fact p.Prime] [CharP k p] (I : Finset ℕ)
    (f : ℕ → MP k) : ∀ᶠ N in atTop, tailSize p I f N := by
  unfold tailSize
  exact (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr
    fun _ _ => (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _

theorem arcPower_sum (p N : ℕ) (e : Exp) :
    (e.sum fun j l => p^2 * tailPower N j * l) = p^2 * tailWt N e := by
  rw [← tailPower_sum, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [mul_assoc]

theorem arcLead_prod (p : ℕ) (e : Exp) (z : k) :
    (∏ j ∈ e.support, (z^(p * tailPower p j)) ^ e j) = z^(p * tailWt p e) := by
  rw [← tailPower_sum, Finsupp.sum, Finset.mul_sum]
  simp_rw [← pow_mul, mul_assoc]
  exact Finset.prod_pow_eq_pow_sum e.support _ _

omit [CharP k p] in
theorem Leading.tail_single (hl : Leading p N I f i d) :
    (((f i).support.filter fun e => Index p i e = Index p i d).filter fun e =>
      p^2 * tailWt N e = p^2 * tailWt N d) = {d} := by
  ext e
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨he,hI⟩,ht⟩
    have hu : (⟨i,e⟩ : EndTerm) ∈ endFace p N I f i d :=
      endFace_mem.mpr ⟨⟨⟨hl.1.1,he⟩,hI⟩,Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) ht⟩
    have eq := hl.endFace_unique hu rfl
    exact congrArg (fun u : EndTerm => u.2) eq
  · rintro rfl
    exact ⟨⟨hl.1.2,rfl⟩,rfl⟩

end ABCHeight.InverseWitt
end
