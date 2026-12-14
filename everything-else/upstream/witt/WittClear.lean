import WittOrder
import WittArcCurve
import WittArcTailDefs

/-!
# The polynomial identity on the projective curve

Use a common bound `D` on all indices. Clearing the two denominators costs
`t ^ D` and a unit. The equality at zero extracts precisely the index-D
terms in the selected layer.
-/

noncomputable section

open Finset Polynomial
namespace ABCHeight.WittArc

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

end ABCHeight.WittArc
