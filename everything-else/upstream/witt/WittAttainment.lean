import WittPrincipal
import WittReversal

/-!
# An inverse-coordinate polynomial attaining the cost bound

Truncate the geometric series after the highest relevant coordinate.
The reversed scaling of each term extends to a polynomial at zero.
-/

noncomputable section

open Finset WittVector
namespace ABCHeight.WittArc

variable {p : ℕ} [Fact p.Prime] {k l : Type*}

def inverseSum [CommRing k] (h : ℕ) (Z : WittVector p k) : WittVector p k :=
  ∑ j ∈ range (h+1), (p : WittVector p k)^j * (-Z)^(j+1)

theorem inverseSum_map [CommRing k] [CommRing l] (h : ℕ) (v : k →+* l)
    (Z : WittVector p k) :
    WittVector.map v (inverseSum h Z) = inverseSum h (WittVector.map v Z) := by
  simp only [inverseSum, map_sum, map_mul, map_pow, map_neg, map_natCast]

private theorem inverse_sum_id [CommRing k] (Z T : WittVector p k)
    (he : Z + T + (p : WittVector p k)*Z*T = 0) (n : ℕ) :
    Z = (∑ j ∈ range n, (p : WittVector p k)^j * (-T)^(j+1)) +
      (p : WittVector p k)^n * (-T)^n * Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [ih]
    rw [sum_range_succ, pow_succ (p : WittVector p k), pow_succ (-T)]
    linear_combination (p : WittVector p k)^n * (-T)^n * he

variable [Field k] [CharP k p]

theorem inverseSum_coeff (Z T : WittVector p k)
    (he : Z + T + (p : WittVector p k)*Z*T = 0) (h : ℕ) :
    (inverseSum h T).coeff h = Z.coeff h := by
  have ht := congrArg (truncate (h+1)) (inverse_sum_id Z T he (h+1))
  rw [map_add, map_mul, map_mul, truncate_ppow, zero_mul, zero_mul, add_zero] at ht
  exact congrArg (fun U : TruncatedWittVector p (h+1) k =>
    U.coeff ⟨h, Nat.lt_succ_self h⟩) ht.symm

def reverseSum {S : Type*} [CommRing S] (h : ℕ) (u : S) (Z : WittVector p S) : WittVector p S :=
  ∑ j ∈ range (h+1), teichmuller p (u^(h-j)) *
    ((p : WittVector p S)^j * (-Z)^(j+1))

omit [CharP k p] in
theorem reverseSum_eq (h : ℕ) {u : k} (hu : u ≠ 0) (Z : WittVector p k) :
    reverseSum h u Z = teichmuller p (u^(h+1)) *
      inverseSum h (teichmuller p u⁻¹ * Z) := by
  rw [reverseSum, inverseSum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjh : j ≤ h := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : u^(h+1) * (u⁻¹)^(j+1) = u^(h-j) := by
    rw [inv_pow, ← pow_sub₀ _ hu (by omega : j+1 ≤ h+1), Nat.add_sub_add_right]
  rw [← mul_neg, mul_pow (teichmuller p u⁻¹), ← he, map_mul, map_pow _ u⁻¹]
  ring

def inverseTerm (p : ℕ) [Fact p.Prime] (h r : ℕ) : MP k :=
  ((inverseSum h (WittVector.mk p MvPolynomial.X : WittVector p (MP k))).coeff h)^r

omit [CharP k p] in
theorem inverseTerm_eval (p : ℕ) [Fact p.Prime] (h r : ℕ) (v : ℕ → k) :
    MvPolynomial.eval v (inverseTerm p h r) =
      ((inverseSum h (WittVector.mk p v)).coeff h)^r := by
  rw [inverseTerm, map_pow, ← WittVector.map_coeff, inverseSum_map]
  have hv : WittVector.map (MvPolynomial.eval v) (WittVector.mk p MvPolynomial.X) =
      WittVector.mk p v := by
    ext j
    exact MvPolynomial.eval_X (f := v) j
  rw [hv]

private theorem reverseSum_map {R S : Type*} [CommRing R] [CommRing S]
    (h : ℕ) (f : R →+* S) (t : R) (Z : WittVector p R) :
    WittVector.map f (reverseSum h t Z) = reverseSum h (f t) (WittVector.map f Z) := by
  simp only [reverseSum, map_sum, map_mul, map_teichmuller, map_pow, map_neg, map_natCast]

open Polynomial

theorem inverseTerm_weight [Infinite k] (h r : ℕ) :
    ∀ e ∈ (inverseTerm p h r : MP k).support, wt p e ≤ (h+1) * p^h * r := by
  apply degree_by_reversal
  intro v
  let Z := WittVector.mk p v
  let Y := reverseSum h X (WittVector.map (C : k →+* k[X]) Z)
  refine ⟨Y.coeff h ^ r, ?_⟩
  intro t ht
  change evalRingHom t _ = _
  rw [map_pow, ← WittVector.map_coeff, inverseTerm_eval]
  have hw : WittVector.map (evalRingHom t) (WittVector.map (C : k →+* k[X]) Z) = Z := by
    ext j
    rw [WittVector.map_coeff, WittVector.map_coeff]
    exact eval_C
  have hw' : WittVector.mk p (fun j => t⁻¹ ^ p ^ j * v j) = teichmuller p t⁻¹ * Z := by
    ext j
    exact (scale_coeff t⁻¹ Z j).symm
  unfold Y
  rw [reverseSum_map, hw, hw', show evalRingHom t X = t from eval_X,
    reverseSum_eq h ht, scale_coeff, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc (h+1) (p^h)]

theorem inverseTerm_presents (h r : ℕ) :
    Presents p ((MvPolynomial.X h : MP k)^r) (inverseTerm p h r) := by
  intro U V hu hv he
  let Z := drop U
  let T := drop V
  have uh : 1 + verschiebung Z = U := by
    simpa only [hu, map_one] using split_W U
  have vh : 1 + verschiebung T = V := by
    simpa only [hv, map_one] using split_W V
  have hz : Z + T + (p : WittVector p k)*Z*T = 0 := by
    apply verschiebung_injective p k
    apply add_left_cancel (a := 1)
    rw [← principal_mul, uh, vh, map_zero, add_zero, he]
  rw [map_pow, MvPolynomial.eval_X, inverseTerm_eval]
  exact congrArg (· ^ r) (inverseSum_coeff Z T hz h).symm

omit [CharP k p] in
theorem inverseTerm_fits [Infinite k] (h r : ℕ) {e : Exp}
    (he : e ∈ (inverseTerm p h r : MP k).support) : Fits (h+1) e := by
  have ht : trim (h+1) (inverseTerm p h r : MP k) = inverseTerm p h r := by
    apply MvPolynomial.funext
    intro v
    rw [eval_trim, inverseTerm_eval, inverseTerm_eval]
    let w := fun j => if j < h+1 then v j else 0
    have H : truncate (h+1) (WittVector.mk p w) = truncate (h+1) (WittVector.mk p v) := by
      apply TruncatedWittVector.ext
      intro i
      exact show w i = v i from ite_eq_left i.isLt
    have K : truncate (h+1) (inverseSum h (WittVector.mk p w)) =
        truncate (h+1) (inverseSum h (WittVector.mk p v)) := by
      simp only [inverseSum, map_sum, map_mul, map_pow, map_neg, H]
    exact congrArg (fun U : TruncatedWittVector p (h+1) k =>
      U.coeff ⟨h, Nat.lt_succ_self h⟩ ^ r) K
  exact mem_trim (h+1) (inverseTerm p h r : MP k) (by rwa [ht])

/-- The factor `h+2` is attained by every power of the last coordinate. -/
theorem attains [Infinite k] (h r : ℕ) :
    ∃ (Q R : MP k) (d : Exp),
      (∀ e ∈ Q.support, Fits (h+1) e) ∧
      (∀ e ∈ R.support, Fits (h+1) e) ∧
      (∀ e ∈ Q.support, principalWeight p e ≤ p^(h+1)*r) ∧
      (∀ e ∈ R.support, principalWeight p e ≤ (h+1)*p^(h+1)*r) ∧
      Presents p Q R ∧ d ∈ Q.support ∧ d h = r := by
  refine ⟨MvPolynomial.X h ^ r, inverseTerm p h r, Finsupp.single h r,
    ?_, fun _ he => inverseTerm_fits h r he, ?_, ?_, inverseTerm_presents h r, ?_, Finsupp.single_eq_same⟩
  · intro e he j hj
    rw [MvPolynomial.support_X_pow, mem_singleton] at he
    subst e
    have hh := mem_singleton.mp (Finsupp.support_single_subset hj)
    exact hh ▸ Nat.lt_succ_self h
  · intro e he
    rw [MvPolynomial.support_X_pow, mem_singleton] at he
    rw [he, principalWeight, Finsupp.sum_single_index (by simp)]
  · intro e he
    rw [principalWeight_eq]
    exact (Nat.mul_le_mul_left p (inverseTerm_weight h r e he)).trans
      (by rw [pow_succ]; exact le_of_eq (by ring))
  · rw [MvPolynomial.support_X_pow]
    exact mem_singleton_self _

end ABCHeight.WittArc
