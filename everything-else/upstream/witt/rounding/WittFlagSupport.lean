import WittFlagShear

/-!
# Support of the two-variable plane

Removing negative powers by a common multiple of the independent
variable gives a polynomial identity. It suffices that the field is infinite.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Infinite k] in
private lemma clear_powers (t u c : k) (hu : u ≠ 0) {w M : ℕ} (hw : w ≤ M) (i : ℕ) :
    u^M * (u^i * (c * (t * (u⁻¹)^w))) = c * t * u^(M+i-w) := by
  have he : u^M * u^i * (u⁻¹)^w = u^(M+i-w) := by
    rw [← pow_add,inv_pow,← pow_sub₀ _ hu (by omega)]
  rw [← he]
  ring

theorem plane_cleared (h : ℕ) (Q : MP k) (R : WittVector p k) (i : ℕ)
    (t : k) {M : ℕ} (hw : ∀ e ∈ (translated h (layer p Q i) R).support, wt p e ≤ M) :
    let G := translated h (layer p Q i) R
    X^M * ((plane h (layer p Q i) R).map (evalRingHom t)) =
      ∑ e ∈ G.support, C (G.coeff e * t^(stairWt p h e)) * X^(M+i-wt p e) := by
  apply eq_of_infinite_eval_eq
  refine ((Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0)).mono ?_
  intro u hu
  have hu' : u ≠ 0 := hu.2
  change eval u _ = eval u _
  rw [eval_mul,eval_pow,eval_X,plane_torus h Q R i t u hu',Finset.mul_sum,eval_finsetSum]
  refine sum_congr rfl fun e he => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X]
  exact clear_powers _ _ _ hu' (hw _ he) _

theorem plane_column (h : ℕ) (Q : MP k) (R : WittVector p k) (i b : ℕ) :
    let G := translated h (layer p Q i) R
    (plane h (layer p Q i) R).coeff b =
      ∑ e ∈ G.support with wt p e + b = i, C (G.coeff e) * X^(stairWt p h e) := by
  let G := translated h (layer p Q i) R
  let M := ∑ e ∈ G.support, wt p e
  have hw (e : Exp) (he : e ∈ G.support) : wt p e ≤ M :=
    single_le_sum (f := wt p) (fun _ _ => Nat.zero_le _) he
  apply Polynomial.funext
  intro t
  have hx := congrArg (fun P => (P : Polynomial k).coeff (M+b)) (plane_cleared h Q R i t hw)
  rw [add_comm M b,coeff_X_pow_mul,coeff_map,coe_evalRingHom,finsetSum_coeff] at hx
  rw [hx,eval_finsetSum,sum_filter]
  refine sum_congr rfl fun e he => ?_
  have hle := hw e he
  rw [coeff_C_mul_X_pow]
  split
  · next hEq =>
    rw [ite_eq_left (show wt p e + b = i by omega),eval_mul,eval_C,eval_pow,eval_X]
  · next hNe =>
    rw [ite_eq_right (show ¬ wt p e + b = i by omega)]

theorem plane_support {h i b a : ℕ} {Q : MP k} {R : WittVector p k}
    (hc : ((plane h (layer p Q i) R).coeff b).coeff a ≠ 0) :
    ∃ e ∈ (translated h (layer p Q i) R).support,
      wt p e + b = i ∧ stairWt p h e = a := by
  rw [plane_column,finsetSum_coeff] at hc
  by_contra! hne
  apply hc
  apply sum_eq_zero
  intro e he
  obtain ⟨he,hb⟩ := mem_filter.mp he
  rw [coeff_C_mul_X_pow,ite_eq_right]
  exact (hne _ he hb).symm

end ABCHeight.WittArc
