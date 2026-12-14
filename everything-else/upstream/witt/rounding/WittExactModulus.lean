import WittFaceCut

/-!
# Congruence only as far as the relevant endpoint residue

The degree comparison needs just one more coefficient than the low
residue of a. This permits an interval of missing displacements that
is shorter than the full Frobenius period.
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a l D e : ℕ}

lemma unit_reduction_pow (e a : ℕ) :
    X^(p*p^e) ∣ ((1+X^p)^a - (1+X^p)^(a%p^e) : Polynomial k) := by
  let W := (1+X^p : Polynomial k)
  have he : W^p^e-1 = X^(p*p^e) := by
    rw [show W = (1+X^p : Polynomial k) from rfl,add_pow_char_pow,one_pow,
      ← pow_mul,add_sub_cancel_left]
  have hdiv := sub_dvd_pow_sub_pow (W^p^e) 1 (a/p^e)
  rw [he,one_pow] at hdiv
  have H := dvd_mul_of_dvd_right hdiv (W^(a%p^e))
  rw [mul_sub,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at H
  exact H

omit [Fact p.Prime] [CharP k p] in
lemma short_congruence_eq {j : ℕ} {P Q : Polynomial k}
    (hP : P.natDegree < j) (hQ : Q.natDegree < j)
    (hd : X^j ∣ P-Q) : P = Q := by
  by_contra hne
  have hl := natDegree_le_of_dvd hd (sub_ne_zero.mpr hne)
  rw [natDegree_X_pow] at hl
  exact (lt_irrefl _) (hl.trans_lt ((natDegree_sub_le ..).trans_lt (max_lt hP hQ)))

lemma low_congruence_at_residue {P Q : Polynomial k}
    (hQ : Q.natDegree ≤ p*D) (hn : Q ≠ 0) (hP : P.natDegree ≤ p*l)
    (ha : l ≤ a%p^e)
    (hd : X^(p*(a%p^e+1)) ∣ Q-(1+X^p)^(a-l)*P) :
    a % p^e ≤ l + D := by
  by_contra! hlt
  have hp := (Fact.out : p.Prime).pos
  let A := a%p^e
  have hA : A < p^e := Nat.mod_lt _ (pow_pos hp _)
  have he : a-l = (A-l)+p^e*(a/p^e) := by
    have := Nat.mod_add_div a (p^e)
    unfold A
    omega
  have hc : (a-l)%p^e = A-l := by
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : A-l < p^e)]
  have hu := dvd_mul_of_dvd_left (unit_reduction_pow (k := k) (p := p) e (a-l)) P
  rw [hc,sub_mul] at hu
  have hdiv : (X : Polynomial k)^(p*(A+1)) ∣ X^(p*p^e) :=
    pow_dvd_pow _ (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hA))
  have hd' := dvd_add hd (hdiv.trans hu)
  rw [sub_add_sub_cancel] at hd'
  have hl : ((1+X^p)^(A-l) * P).natDegree < p*(A+1) := by
    apply natDegree_mul_le.trans_lt
    rw [unit_degree]
    have ht := Nat.add_le_add_left hP (p*(A-l))
    rw [← mul_add,Nat.sub_add_cancel ha] at ht
    exact ht.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp)
  have hq' : Q.natDegree < p*(A+1) :=
    hQ.trans_lt (Nat.mul_lt_mul_of_pos_left (by unfold A; omega) hp)
  have h := short_congruence_eq hq' hl hd'
  rw [h] at hQ hn
  rw [natDegree_mul (unit_nonzero _) (mul_ne_zero_iff.mp hn).2,unit_degree] at hQ
  have hx : A-l ≤ D := Nat.le_of_mul_le_mul_left (by omega : p*(A-l) ≤ p*D) hp
  unfold A at hx
  omega

end ABCHeight.WittArc
