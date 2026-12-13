import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
The critical factor of the Kummer trinomial T^c − v T^b + κ.
This file proves the resultant of two binomials of coprime degrees,
then the discriminant without adjoining their roots.
-/

open Polynomial
namespace TrinomialKummer

noncomputable section
variable {F : Type*} [Field F]

private theorem divideBinomial {n m : ℕ} (hmn : m ≤ n) {a b : F} (hb : b ≠ 0) :
    X^n - C a =
      C b * (X^(n-m) - C (a/b)) + (X^m - C b)*X^(n-m) := by
  rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hb, sub_mul, ← pow_add,
      Nat.add_sub_of_le hmn]
  ring

private theorem topBinomial {n : ℕ} (hn : 0 < n) (a : F) :
    (X^n - C a).coeff n = 1 := by
  rw [coeff_sub, coeff_X_pow_self, coeff_C_of_ne_zero hn.ne', sub_zero]

private theorem negOneSquare (n : ℕ) :
    (-1 : F) ^ (n*n) = (-1)^n := by
  have hn : n*n = n*(n-1)+n := by
    cases n with
    | zero => rfl
    | succ k => simp only [Nat.succ_sub_one]; ring
  rw [hn, pow_add, n.even_mul_pred_self.neg_one_pow, one_mul]
/-- Resultant of monic binomials of coprime positive degrees. -/
theorem resultant_binomial_coprime (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hc : Nat.Coprime n m) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    resultant (X^n - C a) (X^m - C b) n m = (-1)^n * (b^n - a^m) := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · have h' := resultant_add_right_deg (X^n - C a) (X^(m-n) - C (b/a))
        n (m-n) n natDegree_X_pow_sub_C.le
    rw [Nat.sub_add_cancel hlt.le, topBinomial hn, one_pow, one_mul] at h'
    have hdeg : (X^(m-n) : F[X]).natDegree+n ≤ m := by rw [natDegree_X_pow]; omega
    rw [divideBinomial hlt.le ha, resultant_add_mul_right _ _ _ _ _ hdeg
        natDegree_X_pow_sub_C.le, resultant_C_mul_right, h',
        resultant_binomial_coprime n (m-n) hn (by omega)
          ((Nat.coprime_sub_self_right hlt.le).mpr hc) ha (div_ne_zero hb ha),
        div_pow]
    have he : a^m = a^(m-n)*a^n := by rw [← pow_add,Nat.sub_add_cancel hlt.le]
    rw [he]
    field_simp
  · subst m
    obtain rfl := (Nat.coprime_self _).mp hc
    rw [pow_one, resultant_X_sub_C_left _ _ _ (natDegree_X_sub_C_le b)]
    simp [sub_eq_add_neg]
  · have h' := resultant_add_left_deg (X^(n-m) - C (a/b)) (X^m - C b)
        (n-m) m m natDegree_X_pow_sub_C.le
    rw [Nat.sub_add_cancel hgt.le, topBinomial hm, one_pow, mul_one, negOneSquare] at h'
    have hdeg : (X^(n-m) : F[X]).natDegree+m ≤ n := by rw [natDegree_X_pow]; omega
    rw [divideBinomial hgt.le hb, resultant_add_mul_left _ _ _ _ _ hdeg
        natDegree_X_pow_sub_C.le, resultant_C_mul_left, h',
        resultant_binomial_coprime (n-m) m (by omega) hm
          ((Nat.coprime_sub_self_left hgt.le).mpr hc) (div_ne_zero ha hb) hb,
        div_pow]
    have he : b^n = b^(n-m)*b^m := by rw [← pow_add,Nat.sub_add_cancel hgt.le]
    have hs : (-1 : F)^n = (-1)^m * (-1)^(n-m) := by
      rw [← pow_add, Nat.add_sub_of_le hgt.le]
    rw [he,hs]
    field_simp
termination_by n+m
/-- The arithmetic specialization takes v=θ^j and κ=e/((e+b)x). -/
def tri (e b : ℕ) (v k : F) : F[X] :=
  X^(e+b) - C v * X^b + C k

theorem tri_degree {e : ℕ} (he : 0 < e) (b : ℕ) (v k : F) :
    (tri e b v k).natDegree = e+b ∧ (tri e b v k).Monic := by
  let p := C k - C v * X^b
  have hp : p.natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le
  have hlt : p.natDegree < (X^(e+b) : F[X]).natDegree := by rw [natDegree_X_pow]; omega
  have htri : tri e b v k = X^(e+b) + p := by unfold tri p; ring
  rw [htri]
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow _),
    (monic_X_pow _).add_of_left (degree_lt_degree hlt)⟩

theorem tri_derivative {b : ℕ} (hb : 0 < b) (e : ℕ) (v k : F)
    (hc : ((e+b : ℕ) : F) ≠ 0) :
    derivative (tri e b v k) =
        C ((e+b : ℕ) : F) *
           (X^(b-1) * (X^e - C ((b : F)/((e+b : ℕ) : F) * v))) := by
  have hx : (X : F[X])^(e+b-1) = X^(b-1)*X^e := by rw [←pow_add]; congr 1; omega
  have hc' : ((e+b : ℕ) : F) * ((b : F)/((e+b : ℕ) : F) * v) = (b : F)*v := by
    rw [← mul_assoc, mul_div_cancel₀ _ hc]
  rw [tri, derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul,
      derivative_X_pow, derivative_C, add_zero, hx]
  have h := congrArg (C : F →+* F[X]) hc'
  simp only [map_mul] at h
  simp only [map_mul]
  linear_combination X^(b-1) * h
theorem tri_binomial_resultant {e b : ℕ} (he : 0 < e) (hb : 0 < b)
    (heb : Nat.Coprime e b)
    {u v k : F} (hu : u ≠ 0) (hk : k ≠ 0) (hr : v-u ≠ 0) :
    resultant (X^e - C u) (tri e b v k) e (e+b) =
           k^e - (v-u)^e * u^b := by
  have hp : tri e b v k =
      C (-(v-u)) * (X^b - C (k/(v-u))) + (X^e - C u)*X^b := by
    rw [tri, pow_add, map_neg, neg_mul, mul_sub, ← map_mul, mul_div_cancel₀ _ hr,
        map_sub]
    ring
  have hl : (X^b : F[X]).natDegree + e ≤ e+b := by rw [natDegree_X_pow]; omega
  have hdeg := resultant_add_right_deg (X^e - C u) (X^b - C (k/(v-u)))
      e b e natDegree_X_pow_sub_C.le
  rw [Nat.add_comm b e, topBinomial he, one_pow, one_mul] at hdeg
  rw [hp, resultant_add_mul_right _ _ _ _ _ hl natDegree_X_pow_sub_C.le,
      resultant_C_mul_right, hdeg, resultant_binomial_coprime e b he hb heb hu
          (div_ne_zero hk hr), ←mul_assoc, ←mul_pow, mul_neg_one, neg_neg, div_pow,
          mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hr)]
theorem tri_resultant {e b : ℕ} (he : 0 < e) (hb : 0 < b) (heb : Nat.Coprime e b)
    {v k : F} (hk : k ≠ 0) (hc : ((e+b : ℕ) : F) ≠ 0)
    (hu : (b : F)/((e+b : ℕ) : F) * v ≠ 0)
    (hr : v - (b : F)/((e+b : ℕ) : F) * v ≠ 0) :
    resultant (tri e b v k) (derivative (tri e b v k)) (e+b) (e+b-1) =
      ((e+b : ℕ) : F)^(e+b) * k^(b-1) *
        (k^e - (v - (b : F)/((e+b : ℕ) : F) * v)^e *
              ((b : F)/((e+b : ℕ) : F) * v)^b) := by
  let u := (b : F)/((e+b : ℕ) : F) * v
  have hc0 : (tri e b v k).coeff 0 = k := by
    rw [coeff_zero_eq_eval_zero]
    simp [tri, zero_pow hb.ne', zero_pow (show e+b ≠ 0 by omega)]
  have ht := (tri_degree he b v k).1.le
  have h := resultant_mul_left (X^(b-1)) (X^e-C u) (tri e b v k) (e+b) ht
  rw [natDegree_X_pow, natDegree_X_pow_sub_C, show b-1+e=e+b-1 by omega,
      resultant_X_pow_left _ _ _ ht, hc0,
      tri_binomial_resultant he hb heb hu hk hr] at h
  rw [resultant_comm, (e+b).even_mul_pred_self.neg_one_pow, one_mul,
      tri_derivative hb e _ _ hc, resultant_C_mul_left, h, ←mul_assoc]
/-- The factor 1 − (b / c)^b v^c x^e occurs with multiplicity one, c=e+b. -/
theorem tri_discr {e b : ℕ} (he : 0 < e) (hb : 0 < b) (heb : Nat.Coprime e b)
    {v k x : F} (hv : v ≠ 0) (hx : x ≠ 0)
    (hc : ((e+b : ℕ) : F) ≠ 0) (heF : (e : F) ≠ 0) (hbF : (b : F) ≠ 0)
    (hkx : k = (e : F)/(((e+b : ℕ) : F) * x)) :
    (tri e b v k).discr =
      (-1)^((e+b)*(e+b-1)/2) * ((e+b : ℕ) : F)^(e+b) * k^(e+b-1) *
        (1 - ((b : F)/((e+b : ℕ) : F))^b * v^(e+b) * x^e) := by
  let c : F := ((e+b : ℕ) : F)
  have hk : k ≠ 0 := by rw [hkx]; exact div_ne_zero heF (mul_ne_zero hc hx)
  have hu : (b : F)/c * v ≠ 0 := mul_ne_zero (div_ne_zero hbF hc) hv
  have ha : v - (b : F)/c * v = k*x*v := by
    change v - (b : F)/((e+b : ℕ) : F) * v = k*x*v
    rw [hkx]
    field_simp
    push_cast
    ring
  have hr : v - (b : F)/c * v ≠ 0 := by
    rw [ha]
    exact mul_ne_zero (mul_ne_zero hk hx) hv
  obtain ⟨hd, hm⟩ := tri_degree he b v k
  have hpos : 0 < (tri e b v k).degree := by
    rw [← natDegree_pos_iff_degree_pos,hd]
    omega
  have h := resultant_deriv hpos
  rw [hd, hm.leadingCoeff, mul_one, tri_resultant he hb heb hk hc hu hr, ha] at h
  have hs : (-1 : F)^((e+b)*(e+b-1)/2) * (-1)^((e+b)*(e+b-1)/2) = 1 := by
    rw [←pow_add, ←two_mul, pow_mul]
    simp
  have hp : k^(e+b-1) = k^(b-1) * k^e := by rw [←pow_add]; congr 1; omega
  calc
    _ = (-1 : F)^((e+b)*(e+b-1)/2) *
          ((-1)^((e+b)*(e+b-1)/2)*(tri e b v k).discr) := by
            rw [←mul_assoc,hs,one_mul]
    _ = _ := by
      rw [←h, hp, pow_add v, mul_pow, mul_pow, mul_pow]
      ring

end
end TrinomialKummer

#print axioms TrinomialKummer.resultant_binomial_coprime
#print axioms TrinomialKummer.tri_resultant
#print axioms TrinomialKummer.tri_discr
