import InverseWittBoundary

noncomputable section

section
/-!
# Removing the lowest-coordinate residue

The degree pair can be rounded first. The selected part of the polynomial
has a common power of coordinate zero. Its quotient only uses weights
divisible by p, and the same chart shifts its layer labels by the removed
power because the normalized coordinate zero is 1.
-/

namespace ABCHeight.InverseWitt

open Finset MvPolynomial

variable {k : Type*} [Field k] {p r h : ℕ} {Q P : MP k} {z : Exp}

lemma wt_add (p : ℕ) (u v : Exp) : wt p (u+v) = wt p u + wt p v := by
  unfold wt
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

lemma wt_shift (p r : ℕ) (z : Exp) : wt p (Finsupp.single 0 r + z) = r + wt p z := by
  rw [wt_add]
  congr 1
  simp [wt]

def Stripped (p r : ℕ) (Q P : MP k) : Prop :=
  X 0 ^ r * P = selectTerms Q (Q.support.filter fun e => wt p e % p = r)

lemma strip_exists (p r : ℕ) (Q : MP k) : ∃ P, Stripped p r Q P := by
  have hd : (X 0 ^ r : MP k) ∣ selectTerms Q (Q.support.filter fun e => wt p e % p = r) := by
    unfold selectTerms
    apply Finset.dvd_sum
    intro e he
    have hr := (mem_filter.mp he).2
    rw [wt_mod] at hr
    have hle : Finsupp.single 0 r ≤ e :=
      Finsupp.single_le_iff.mpr (hr ▸ Nat.mod_le _ _)
    refine ⟨monomial (e - Finsupp.single 0 r) (Q.coeff e),?_⟩
    rw [X_pow_eq_monomial,monomial_mul_monomial,add_tsub_cancel_of_le hle,one_mul]
  obtain ⟨P,hP⟩ := hd
  exact ⟨P,hP.symm⟩

lemma Stripped.mem (H : Stripped p r Q P) (d : Exp) :
    d ∈ P.support ↔ Finsupp.single 0 r + d ∈ Q.support ∧
      wt p (Finsupp.single 0 r + d) % p = r := by
  let e := Finsupp.single 0 r + d
  have he : d ∈ P.support ↔ e ∈ (X 0 ^ r * P).support := by
    rw [mem_support_iff,mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
  rw [he,show X 0 ^ r * P = _ from H,mem_selectTerms,mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h,h.1⟩⟩

lemma Stripped.lift (H : Stripped p r Q P) (hz : z ∈ Q.support) (hr : wt p z%p = r) :
    ∃ d ∈ P.support, z = Finsupp.single 0 r + d := by
  have ht := hr
  rw [wt_mod] at ht
  have hle : Finsupp.single 0 r ≤ z :=
    Finsupp.single_le_iff.mpr (ht ▸ Nat.mod_le _ _)
  have he := add_tsub_cancel_of_le hle
  exact ⟨_,(H.mem _).mpr (by rw [he]; exact ⟨hz,hr⟩),he.symm⟩

lemma Stripped.fits (H : Stripped p r Q P)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e) :
    ∀ e ∈ P.support, Fits (h+1) e := by
  intro e he j hj
  apply hQ _ ((H.mem e).mp he).1 j
  rw [Finsupp.mem_support_iff,Finsupp.add_apply]
  have hj' := Finsupp.mem_support_iff.mp hj
  omega

lemma Stripped.coeff (H : Stripped p r Q P) (d : Exp)
    (hr : (r+wt p d)%p = r) : P.coeff d = Q.coeff (Finsupp.single 0 r + d) := by
  rw [show P.coeff d = (X 0^r * P).coeff (Finsupp.single 0 r + d) by
    rw [X_pow_eq_monomial,coeff_monomial_mul,one_mul]]
  rw [show X 0^r * P = _ from H,coeff_selectTerms]
  simp only [mem_filter,wt_shift,hr,and_true]
  split
  · rfl
  · next hn => exact (notMem_support_iff.mp (fun h => hn h)).symm

lemma coeff_layer (p i : ℕ) (Q : MP k) (d : Exp) :
    (layer p Q i).coeff d = if wt p d = i then Q.coeff d else 0 := by
  rw [layer,coeff_selectTerms]
  simp only [mem_filter]
  by_cases hd : d ∈ Q.support
  · simp [hd]
  · simp [hd,notMem_support_iff.mp hd]

lemma Stripped.layer_eq (H : Stripped p r Q P) (i : ℕ) (hi : (r+i)%p = r) :
    layer p Q (r+i) = X 0^r * layer p P i := by
  ext d
  rw [coeff_layer,X_pow_eq_monomial,coeff_monomial_mul']
  by_cases hd : wt p d = r+i
  · have hr' : wt p d%p = r := by rw [hd,hi]
    rw [wt_mod] at hr'
    have hle : Finsupp.single 0 r ≤ d :=
      Finsupp.single_le_iff.mpr (hr' ▸ Nat.mod_le _ _)
    have hw : wt p (d-Finsupp.single 0 r) = i := by
      apply Nat.add_left_cancel (n := r)
      rw [← wt_shift,add_tsub_cancel_of_le hle,hd]
    rw [ite_eq_left hd,ite_eq_left hle,one_mul,coeff_layer,ite_eq_left hw,
      H.coeff _ (by rw [hw,hi]),add_tsub_cancel_of_le hle]
  · rw [ite_eq_right hd]
    split
    · next hle =>
      rw [one_mul,coeff_layer,ite_eq_right]
      intro he
      apply hd
      rw [← he,← wt_shift,add_tsub_cancel_of_le hle]
    · rfl

lemma Stripped.pushIndex (H : Stripped p r Q P) {i : ℕ} (hi : i ∈ weights p P) :
    r+i ∈ weights p Q ∧ (r+i)%p = r := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  rw [← wt_shift]
  exact ⟨mem_image_of_mem _ ((H.mem _).mp he).1,((H.mem _).mp he).2⟩

lemma Stripped.weights_eq (H : Stripped p r Q P) :
    (weights p Q).filter (fun i => i%p = r) = (weights p P).image (fun i => r+i) := by
  ext i
  rw [mem_filter]
  constructor
  · intro hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi.1
    obtain ⟨e,he,heq⟩ := H.lift hd hi.2
    exact mem_image.mpr ⟨wt p e,mem_image_of_mem _ he,by rw [heq,wt_shift]⟩
  · intro hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    exact H.pushIndex hl

lemma Stripped.mod_zero (H : Stripped p r Q P) {i : ℕ} (hi : i ∈ weights p P) :
    i % p = 0 := by
  obtain ⟨_,hr⟩ := H.pushIndex hi
  have he := Nat.mod_add_div (r+i) p
  rw [hr] at he
  have he' : i = p*((r+i)/p) := by omega
  exact Nat.mod_eq_zero_of_dvd ⟨_,he'⟩

variable [Fact p.Prime] [CharP k p]

lemma Stripped.chart_eq (H : Stripped p r Q P) (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    {i : ℕ} (hi : i ∈ weights p P) (W : WittVector p k) :
    MvPolynomial.eval W.coeff (chart p h Q (r+i)) =
      MvPolynomial.eval W.coeff (chart p h P i) := by
  rw [chart_eval hQ,chart_eval (H.fits hQ),H.layer_eq i (H.pushIndex hi).2,map_mul,
    map_pow,eval_X,B_zero,one_pow,one_mul]

end ABCHeight.InverseWitt
end

section
/-!
# Opposite degree bounds for principal Witt units

A polynomial in the coordinates of a principal unit omits the initial one.
Variable `j` is the coordinate in Witt position `j+1` and has weight `p^(j+1)`.
-/

open WittVector

namespace ABCHeight.InverseWitt

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]

theorem principal_mul (Z T : WittVector p k) :
    (1 + verschiebung Z) * (1 + verschiebung T) =
      1 + verschiebung (Z + T + (p : WittVector p k) * Z * T) := by
  have hp : (p : WittVector p k) * Z * T = Z * frobenius (verschiebung T) := by
    rw [frobenius_verschiebung]; ring
  rw [hp, map_add, map_add, verschiebung_mul_frobenius]
  ring

theorem principal_succ (Z : WittVector p k) (j : ℕ) :
    (1 + verschiebung Z : WittVector p k).coeff (j+1) = Z.coeff j := by
  simpa only [map_one] using teich_add_V (1 : k) Z j

/-- Two polynomial descriptions, one on principal units and the other on
their inverses. The identity only has to hold on the given field. -/
def Presents (p : ℕ) [Fact p.Prime] (Q R : MP k) : Prop :=
  ∀ U V : WittVector p k, U.coeff 0 = 1 → V.coeff 0 = 1 → U * V = 1 →
    MvPolynomial.eval (fun j => U.coeff (j+1)) Q =
      MvPolynomial.eval (fun j => V.coeff (j+1)) R

theorem Presents.onInverse {Q R : MP k} (he : Presents p Q R) : OnInverse p Q R := by
  intro Z T h
  have hz : ∀ W : WittVector p k, (1 + verschiebung W : WittVector p k).coeff 0 = 1 :=
    fun W => by rw [add_coeff_zero, one_coeff_zero, verschiebung_coeff_zero, add_zero]
  have h' := he _ _ (hz Z) (hz T) (by rw [principal_mul, h, map_zero, add_zero])
  simp only [principal_succ] at h'
  exact h'

end ABCHeight.InverseWitt
end

section
/-!
# Bounding a weighted degree by reversal in one variable

A polynomial whose reversed scaling extends across zero has no terms
beyond the reversing weight. Infinitude of the field lets us test the
extension separately on each line.
-/

open Finset Polynomial
namespace ABCHeight.InverseWitt

variable {k : Type*} [Field k] {p b D : ℕ}

private def reverseAt (p D : ℕ) (Q : MP k) (v : ℕ → k) : k[X] :=
  ∑ e ∈ Q.support, C (Q.coeff e * ∏ j ∈ e.support, v j ^ e j) * X^(D-wt p e)

private theorem reverseAt_zero (Q : MP k) (v : ℕ → k)
    (hD : ∀ e ∈ Q.support, wt p e ≤ D) :
    (reverseAt p D Q v).eval 0 = MvPolynomial.eval v (layer p Q D) := by
  classical
  rw [reverseAt, eval_finsetSum, layer, selectTerms, map_sum, sum_filter]
  refine sum_congr rfl fun e he => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, MvPolynomial.eval_monomial, Finsupp.prod]
  split
  next h => rw [h, Nat.sub_self, pow_zero, mul_one]
  next h => rw [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne (hD e he) h)).ne', mul_zero]

private theorem reverseAt_eval (Q : MP k) (v : ℕ → k)
    (hD : ∀ e ∈ Q.support, wt p e ≤ D) {t : k} (ht : t ≠ 0) :
    (reverseAt p D Q v).eval t =
      t^D * MvPolynomial.eval (fun j => t⁻¹^(p^j) * v j) Q := by
  rw [reverseAt, eval_finsetSum, MvPolynomial.eval_eq, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hw : (∑ j ∈ e.support, p^j * e j) = wt p e := rfl
  rw [hw, inv_pow]
  have hc : t^D * (t^wt p e)⁻¹ = t^(D-wt p e) := by
    rw [← pow_sub₀ _ ht (hD e he)]
  conv_rhs => rw [mul_left_comm _ (Q.coeff e), ← mul_assoc _ _ (∏ j ∈ _, _), hc]
  ring

theorem degree_by_reversal [Infinite k] {Q : MP k}
    (hre : ∀ v : ℕ → k, ∃ P : k[X], ∀ t : k, t ≠ 0 →
      P.eval t = t^b * MvPolynomial.eval (fun j => t⁻¹^(p^j) * v j) Q) :
    ∀ d ∈ Q.support, wt p d ≤ b := by
  intro d hd
  obtain ⟨e, he, hD⟩ := Q.support.exists_max_image (wt p) ⟨d, hd⟩
  let D := wt p e
  apply (hD d hd).trans
  by_contra! hgt
  have ht : layer p Q D = 0 := by
    apply MvPolynomial.funext
    intro v
    obtain ⟨P, hp⟩ := hre v
    have hh : reverseAt p D Q v = X^(D-b) * P := by
      apply eq_on_chart (a := 1) (g := 1) eval_one eval_one
      intro t ht _ _
      rw [reverseAt_eval Q v hD ht, eval_mul, eval_pow, eval_X, hp t ht,
        ← mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le]
    rw [← reverseAt_zero Q v hD, hh, eval_mul, eval_pow, eval_X,
      zero_pow (Nat.sub_pos_of_lt hgt).ne', zero_mul, map_zero]
  have hm : e ∈ (layer p Q D).support := (mem_layer _ _ _ _).mpr ⟨he, rfl⟩
  rw [ht, MvPolynomial.support_zero] at hm
  exact notMem_empty _ hm

end ABCHeight.InverseWitt
end

section
/-!
# An inverse-coordinate polynomial attaining the cost bound

Truncate the geometric series after the highest relevant coordinate.
The reversed scaling of each term extends to a polynomial at zero.
-/

open Finset WittVector
namespace ABCHeight.InverseWitt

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

end ABCHeight.InverseWitt
end

section
/-!
# An exact split of inverse Witt coordinates at every position

The opposite side retains the ordinary geometric sum, while the
first side retains only the prefix of the opposite vector. The
discarded terms are a product with at least h+1 vanishing entries.
-/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]

def partialSum (b : ℕ) (Z : WittVector p k) : WittVector p k :=
  ∑ j ∈ range b, (p : WittVector p k)^j * (-Z)^(j+1)

/-- Take the first b entries in the chart with opposite sign.
This avoids a negation carry in characteristic two. -/
def head (b : ℕ) (Z : WittVector p k) : WittVector p k :=
  -init b (-Z)

def left (b : ℕ) (Z : WittVector p k) : WittVector p k :=
  Z + p * Z * head b (partialSum b Z)

def right (a b : ℕ) (T : WittVector p k) : WittVector p k :=
  -T - p * partialSum a T * (T - head b T)

lemma prefix_remainder (Z T : WittVector p k)
    (he : Z + T + (p : WittVector p k)*Z*T = 0) (n : ℕ) :
    Z = partialSum n T + (p : WittVector p k)^n * (-T)^n * Z := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    unfold partialSum at ih ⊢
    conv_lhs => rw [ih]
    rw [sum_range_succ, pow_succ (p : WittVector p k), pow_succ (-T)]
    linear_combination (p : WittVector p k)^n * (-T)^n * he

omit [Fact p.Prime] in
lemma coeff_init (b : ℕ) (Z : WittVector p k) (j : ℕ) :
    (init b Z).coeff j = if j < b then Z.coeff j else 0 := by
  simp only [init,select,coeff_mk]
  split_ifs <;> rfl

variable [CharP k p]

lemma init_prefix (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (b : ℕ) :
    head b (partialSum b Z) = head b T := by
  have he' : T+Z+(p : WittVector p k)*T*Z = 0 := by
    linear_combination he
  have H := congrArg (truncate b) (prefix_remainder T Z he' b)
  have h0 : truncate b ((p : WittVector p k)^b) = 0 := by
    apply TruncatedWittVector.ext
    intro i
    rw [coeff_truncate,TruncatedWittVector.coeff_zero]
    simpa only [one_mul] using mul_pow_charP_coeff_zero (1 : WittVector p k) i.isLt
  rw [map_add,map_mul,map_mul,h0,zero_mul,zero_mul,add_zero] at H
  rw [head,head]
  congr 1
  have H := congrArg Neg.neg H
  rw [← map_neg,← map_neg] at H
  ext1 j
  rw [coeff_init,coeff_init]
  split
  · exact congrArg (fun U : TruncatedWittVector p b k => U.coeff ⟨j,by assumption⟩) H.symm
  · rfl

lemma low_vanish (T L : WittVector p k) (a b : ℕ) :
    ∀ j < b+a, (L * (T-head b T) * p^a).coeff j = 0 := by
  have h0 : truncate b (T-head b T) = 0 := by
    have H : truncate b (init b (-T)) = truncate b (-T) := by
      apply TruncatedWittVector.ext
      intro i
      rw [coeff_truncate,coeff_truncate,coeff_init,ite_eq_left i.isLt]
    rw [head,map_sub,map_neg,H,map_neg,neg_neg,sub_self]
  have h1 : truncate b (L * (T-head b T)) = 0 := by
    rw [map_mul,h0,mul_zero]
  intro j hj
  by_cases hu : j < a
  · exact mul_pow_charP_coeff_zero _ hu
  obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hu)
  have he : (L*(T-head b T)).coeff u = 0 := by
    have hh := congrArg (fun U : TruncatedWittVector p b k => U.coeff ⟨u,by omega⟩) h1
    rw [coeff_truncate,TruncatedWittVector.coeff_zero] at hh
    exact hh
  rw [hu',add_comm a u,mul_pow_charP_coeff_succ,he,zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne']

lemma split_coeff (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (a b : ℕ) :
    (left b Z).coeff (a+b) = (right a b T).coeff (a+b) := by
  have hc : left b Z - right a b T =
      (-((-T)^a*Z)) * (T-head b T) * p^(a+1) := by
    rw [left,right,init_prefix Z T he b,pow_succ]
    have hZ := prefix_remainder Z T he a
    linear_combination he - ((p : WittVector p k)*(T-head b T))*hZ
  apply low_eq_of_sub_zero _ _ (b+(a+1)) _ (a+b) (by omega)
  rw [hc]
  exact low_vanish T _ (a+1) b

end ABCHeight.InverseWitt.Mesh
end

section
/-! # The weight of a single-coordinate monomial -/

namespace ABCHeight.InverseWitt

open Finset MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

lemma slot_weight (p h a : ℕ) : wt p (Finsupp.single h a) = p^h*a := by
  rw [wt,Finsupp.sum_single_index (by simp)]

end ABCHeight.InverseWitt
end

section
/-! # Products and sums with both slot support and degree control -/

namespace ABCHeight.InverseWitt.Mesh

open Finset MvPolynomial
open scoped Pointwise

variable {p n m j L : ℕ} {k : Type*} [Field k] {P Q : MP k}

def Box (L p n : ℕ) (Q : MP k) : Prop :=
  ∀ e ∈ Q.support, Fits L e ∧ wt p e ≤ n

lemma Box.mono (h : Box L p n Q) (hn : n ≤ m) : Box L p m Q :=
  fun _ he => ⟨(h _ he).1,(h _ he).2.trans hn⟩

lemma Box.const (p : ℕ) (c : k) : Box L p 0 (C c) := by
  classical
  intro e he
  rw [support_C] at he
  split at he
  · exact (notMem_empty e he).elim
  · rw [mem_singleton.mp he]
    simp [Fits,wt]

lemma Box.one (p : ℕ) : Box L p 0 (1 : MP k) := by simpa using Box.const p (1:k)
lemma Box.zero (p n : ℕ) : Box L p n (0 : MP k) := by simp [Box]

lemma Box.var (p : ℕ) (hj : j < L) : Box L p (p^j) (X j : MP k) := by
  intro e he
  rw [support_X,mem_singleton] at he
  subst e
  constructor
  · intro i hi
    have := mem_singleton.mp (Finsupp.support_single_subset hi)
    omega
  · rw [slot_weight,mul_one]

lemma Box.sub (h : Box L p n P) (g : Box L p n Q) :
    Box L p n (P-Q) := by
  intro e he
  by_cases hh : e ∈ P.support
  · exact h _ hh
  apply g
  by_contra ht
  rw [mem_support_iff] at he
  exact he (by simp [notMem_support_iff.mp hh,notMem_support_iff.mp ht])

lemma Box.mul (h : Box L p n P) (g : Box L p m Q) :
    Box L p (n+m) (P*Q) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  obtain ⟨hu,hv⟩ := h _ ha
  obtain ⟨hw,hz⟩ := g _ hb
  refine ⟨?_,by rw [wt_add]; exact Nat.add_le_add hv hz⟩
  intro i hi
  rw [Finsupp.support_add_eq_union,mem_union] at hi
  exact hi.elim (hu i) (hw i)

lemma Box.pow (h : Box L p n P) (r : ℕ) :
    Box L p (n*r) (P^r) := by
  induction r with
  | zero => rw [pow_zero,mul_zero]; exact Box.one p
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Weighted coordinate bounds under Witt addition and subtraction -/

namespace ABCHeight.InverseWitt.Mesh

open WittVector Finset
variable {p n L : ℕ} {k : Type*} [Field k] {P : MP k}

def cut (L : ℕ) (v : ℕ → k) : ℕ → k := fun j => if j < L then v j else 0
def dilate (t : k) (p : ℕ) (v : ℕ → k) : ℕ → k := fun j => t⁻¹^(p^j)*v j

lemma Box.at_cut (H : Box L p n P) (v : ℕ → k) :
    MvPolynomial.eval (cut L v) P = MvPolynomial.eval v P := by
  have he : trim L P = P := by
    classical
    unfold trim
    rw [filter_eq_self.mpr (fun d hd => (H d hd).1)]
    ext d
    rw [coeff_selectTerms]
    split
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp ‹d ∉ P.support›).symm
  exact (eval_trim L P v).symm.trans (congrArg (MvPolynomial.eval v) he)

open Polynomial

lemma Box.reversal (H : Box L p n P) (v : ℕ → k) :
    ∃ B : Polynomial k, ∀ t : k, t ≠ 0 →
      B.eval t = t^n * MvPolynomial.eval (dilate t p v) P := by
  refine ⟨∑ e ∈ P.support, C (P.coeff e * ∏ j ∈ e.support, v j ^ e j) * X^(n-wt p e),?_⟩
  intro t ht
  rw [eval_finsetSum,MvPolynomial.eval_eq,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X]
  simp_rw [dilate,mul_pow,← pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum]
  have hw : (∑ j ∈ e.support, p^j * e j) = wt p e := rfl
  rw [hw,inv_pow]
  have hc : t^n * (t^wt p e)⁻¹ = t^(n-wt p e) := by
    rw [← pow_sub₀ _ ht (H e he).2]
  conv_rhs => rw [mul_left_comm _ (P.coeff e),← mul_assoc _ _ (∏ j ∈ _, _),hc]
  ring

variable [Fact p.Prime] [CharP k p] [Infinite k] {U V : WittVector p (MP k)}

def Small (L n : ℕ) (U : WittVector p (MP k)) : Prop :=
  ∀ j, Box L p (n*p^j) (U.coeff j)

def readAt (U : WittVector p (MP k)) (v : ℕ → k) := WittVector.map (MvPolynomial.eval v) U

omit [CharP k p] [Infinite k] in
lemma Small.cut_eq (H : Small L n U) (v : ℕ → k) : readAt U (cut L v) = readAt U v := by
  ext1 j
  exact (H j).at_cut v

omit [Infinite k] in
lemma Small.reverse (H : Small L n U) (v : ℕ → k) :
    ∃ B : WittVector p (Polynomial k), ∀ t : k, t ≠ 0 →
      WittVector.map (evalRingHom t) B = teichmuller p (t^n) * readAt U (dilate t p v) := by
  choose B hB using fun j => (H j).reversal v
  refine ⟨WittVector.mk p B,?_⟩
  intro t ht
  ext1 j
  rw [scale_coeff,← pow_mul]
  exact hB j t ht

lemma Small.of_reverse
    (hc : ∀ v, readAt U (cut L v) = readAt U v)
    (hr : ∀ v, ∃ B : WittVector p (Polynomial k), ∀ t : k, t ≠ 0 →
      WittVector.map (evalRingHom t) B = teichmuller p (t^n) * readAt U (dilate t p v)) :
    Small L n U := by
  intro j e he
  constructor
  · have hh : trim L (U.coeff j) = U.coeff j := by
      apply MvPolynomial.funext
      intro v
      rw [eval_trim]
      exact congrArg (fun W => WittVector.coeff W j) (hc v)
    exact mem_trim _ _ (by rwa [hh])
  · apply degree_by_reversal _ e he
    intro v
    obtain ⟨B,hB⟩ := hr v
    refine ⟨B.coeff j,?_⟩
    intro t ht
    have hh := congrArg (fun W => WittVector.coeff W j) (hB t ht)
    rw [scale_coeff,← pow_mul] at hh
    exact hh

lemma Small.add (H : Small L n U) (K : Small L n V) : Small L n (U+V) := by
  apply Small.of_reverse
  · intro v
    have hu := H.cut_eq v
    have hv := K.cut_eq v
    unfold readAt at *
    rw [map_add,map_add,hu,hv]
  · intro v
    obtain ⟨A,hA⟩ := H.reverse v
    obtain ⟨B,hB⟩ := K.reverse v
    refine ⟨A+B,fun t ht => ?_⟩
    rw [map_add,hA t ht,hB t ht,← mul_add]
    unfold readAt
    rw [map_add]

lemma Small.neg (H : Small L n U) : Small L n (-U) := by
  apply Small.of_reverse
  · intro v
    have hu := H.cut_eq v
    unfold readAt at *
    rw [map_neg,map_neg,hu]
  · intro v
    obtain ⟨A,hA⟩ := H.reverse v
    refine ⟨-A,fun t ht => ?_⟩
    rw [map_neg,hA t ht]
    unfold readAt
    rw [map_neg,mul_neg]

lemma Small.sub (H : Small L n U) (K : Small L n V) : Small L n (U-V) := by
  rw [sub_eq_add_neg]
  exact H.add K.neg

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Small.mono {m : ℕ} (H : Small L n U) (hm : n ≤ m) : Small L m U :=
  fun j => (H j).mono (Nat.mul_le_mul_right _ hm)

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Cost of the two presentations of a split coordinate -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset Polynomial
variable {p n m L : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]
    {U V : WittVector p (MP k)}

lemma Small.mul (H : Small L n U) (K : Small L m V) : Small L (n+m) (U*V) := by
  apply Small.of_reverse
  · intro v
    have hu := H.cut_eq v
    have hv := K.cut_eq v
    unfold readAt at *
    rw [map_mul,map_mul,hu,hv]
  · intro v
    obtain ⟨A,hA⟩ := H.reverse v
    obtain ⟨B,hB⟩ := K.reverse v
    refine ⟨A*B,fun t ht => ?_⟩
    rw [map_mul,hA t ht,hB t ht,pow_add,map_mul]
    unfold readAt
    rw [map_mul]
    ring

lemma Small.nat (r : ℕ) : Small L 0 (r : WittVector p (MP k)) := by
  apply Small.of_reverse
  · intro v
    simp [readAt]
  · intro v
    refine ⟨r,fun t _ => ?_⟩
    simp [readAt]

lemma Small.pow (H : Small L n U) (r : ℕ) : Small L (n*r) (U^r) := by
  induction r with
  | zero => simpa using (Small.nat (L := L) (p := p) (k := k) 1)
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul H

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Small.truncate (H : Small L n U) (b : ℕ) : Small L n (init b U) := by
  intro j
  rw [coeff_init]
  split
  · exact H j
  · exact Box.zero _ _

lemma Small.head (H : Small L n U) (b : ℕ) : Small L n (Mesh.head b U) :=
  (H.neg.truncate b).neg

lemma Small.partial (H : Small L 1 U) (b : ℕ) : Small L b (partialSum b U) := by
  induction b with
  | zero =>
    simp only [partialSum,range_zero,sum_empty]
    simpa using (Small.nat (L := L) (p := p) (k := k) 0)
  | succ b ih =>
    rw [partialSum,sum_range_succ]
    apply (ih.mono (Nat.le_succ b)).add
    simpa only [zero_mul,zero_add,one_mul] using
      ((Small.nat (L := L) (k := k) (p := p) p).pow b).mul (H.neg.pow (b+1))

lemma Small.left (H : Small L 1 U) (b : ℕ) : Small L (b+1) (left b U) := by
  apply (H.mono (by omega : 1 ≤ b+1)).add
  simpa only [zero_add,Nat.add_comm 1 b] using
    ((Small.nat p).mul H).mul ((H.partial b).head b)

lemma Small.right (H : Small L 1 U) (a b : ℕ) : Small L (a+1) (right a b U) := by
  apply (H.neg.mono (by omega : 1 ≤ a+1)).sub
  simpa only [zero_add] using
    ((Small.nat p).mul (H.partial a)).mul (H.sub (H.head b))

end ABCHeight.InverseWitt.Mesh
end
