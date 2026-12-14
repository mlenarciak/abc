import InverseWittLeading

noncomputable section

section
/-!
# Monomials on the t=0 boundary of the Witt arc

The hth coordinate is pinned at one. The remaining independent
coordinates detect a slice of the polynomial without cancellation.
-/

namespace ABCHeight.InverseWitt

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

end ABCHeight.InverseWitt
end

section
/-!
# Simultaneous visibility at the boundary

One Witt vector with hth coordinate zero witnesses every nonempty
exponent slice of the same weighted-homogeneous polynomial.
-/

namespace ABCHeight.InverseWitt

open Finset Polynomial WittVector

variable {k : Type*} [Field k] {p h i : ℕ} {P : MP k} {d : Exp}

def boundarySlice (p h : ℕ) (P : MP k) (d : Exp) :=
  selectTerms P (P.support.filter fun e => boundaryWt p h e = boundaryWt p h d)

theorem boundarySlice_ne (p h : ℕ) (hd : d ∈ P.support) :
    boundarySlice p h P d ≠ 0 := by
  have hh : d ∈ (boundarySlice p h P d).support :=
    (mem_selectTerms ..).mpr ⟨mem_filter.mpr ⟨hd,rfl⟩,hd⟩
  intro hz
  simp [hz] at hh

theorem boundarySlices_visible [Infinite k] (p h : ℕ) (P : MP k) :
    ∃ v : ℕ → k, ∀ d ∈ P.support, MvPolynomial.eval v (boundarySlice p h P d) ≠ 0 := by
  let G := ∏ d ∈ P.support, boundarySlice p h P d
  have hn : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hd => boundarySlice_ne p h hd
  have hex : ∃ v : ℕ → k, MvPolynomial.eval v G ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun v => by rw [h, map_zero])
  obtain ⟨v,hv⟩ := hex
  unfold G at hv
  rw [map_prod, Finset.prod_ne_zero_iff] at hv
  exact ⟨v,hv⟩

variable [Fact p.Prime]

theorem boundarySlice_eval (hw : ∀ e ∈ P.support, wt p e = i) (hd : d ∈ P.support)
    (h : ℕ) (v : ℕ → k) :
    MvPolynomial.eval v (boundarySlice p h P d) =
      v h ^ d h * (boundaryPoly p h P v).coeff (i - p^h * d h) := by
  have hpow : i - p^h * d h = boundaryWt p h d := by
    have H := boundary_split p h d
    rw [hw d hd] at H
    omega
  rw [hpow,boundarySlice,selectTerms,map_sum,sum_filter,
    boundaryPoly,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [coeff_C_mul_X_pow]
  by_cases hh : boundaryWt p h e = boundaryWt p h d
  · have htop : e h = d h := by
      have E := boundary_split p h e
      have D := boundary_split p h d
      rw [hw _ he,hh] at E
      rw [hw _ hd] at D
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _)
        (Nat.add_right_cancel (E.symm.trans D))
    rw [ite_eq_left hh,ite_eq_left hh.symm,MvPolynomial.eval_monomial,Finsupp.prod,
      boundary_product h v e,htop]
    ring
  · rw [ite_eq_right hh,ite_eq_right (Ne.symm hh),mul_zero]

variable [Infinite k] [CharP k p]

theorem boundary_plane (hP : ∀ e ∈ P.support, Fits (h+1) e) (v : ℕ → k) :
    (plane h P (boundaryVector p h v)).map (evalRingHom 0) = boundaryPoly p h P v := by
  apply Polynomial.funext
  intro u
  rw [plane_eval,boundary_eval hP]

theorem simultaneous_boundary (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (hw : ∀ e ∈ P.support, wt p e = i) :
    ∃ R : WittVector p k, R.coeff h = 0 ∧ ∀ d ∈ P.support,
      ((plane h P R).map (evalRingHom 0)).coeff (i - p^h * d h) ≠ 0 := by
  obtain ⟨v,hv⟩ := boundarySlices_visible p h P
  refine ⟨boundaryVector p h v,boundaryVector_top ..,fun d hd => ?_⟩
  rw [boundary_plane hP]
  intro hz
  exact hv d hd (by rw [boundarySlice_eval hw hd, hz, mul_zero])

theorem boundary_witness (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (hw : ∀ e ∈ P.support, wt p e = i) (hd : d ∈ P.support) :
    ∃ R : WittVector p k, ((plane h P R).map (evalRingHom 0)).coeff (i - p^h * d h) ≠ 0 := by
  obtain ⟨R,_,hR⟩ := simultaneous_boundary hP hw
  exact ⟨R,hR d hd⟩

end ABCHeight.InverseWitt
end

section
/-!
# Choosing a leading term for the two degree estimates

For sufficiently large integer bases the weighted tail degrees of any finite
list of distinct tails separate them. The proof uses polynomials over the
integers even when the coefficient field has positive characteristic.
-/

open Finset Filter
namespace ABCHeight.InverseWitt

private def recordTail (d : Exp) : Polynomial ℤ :=
  ∑ j ∈ d.support, Polynomial.C (if j = 0 then 0 else (d j : ℤ)) * Polynomial.X ^ j

private lemma coefficient_recordTail (d : Exp) {j : ℕ} (hj : 0 < j) :
    (recordTail d).coeff j = (d j : ℤ) := by
  rw [recordTail, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : j ∈ d.support
  · rw [sum_eq_single_of_mem j h]
    · simp [hj.ne']
    · intro r _ hr
      simp [Ne.symm hr]
  · have hd : d j = 0 := by simpa [Finsupp.mem_support_iff] using h
    rw [hd, Nat.cast_zero]
    exact sum_eq_zero fun r hr => ite_eq_right (by rintro rfl; exact h hr)

private lemma eval_recordTail (d : Exp) (n : ℕ) :
    (recordTail d).eval (n : ℤ) = ↑(tailWt n d) := by
  rw [recordTail, Polynomial.eval_finsetSum, tailWt, Finsupp.sum, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = 0 <;> simp [h, mul_comm]

private lemma separate (d e : Exp) : ∀ᶠ n : ℕ in atTop,
    tailWt n d = tailWt n e → ∀ j, 0 < j → d j = e j := by
  by_cases h : recordTail d = recordTail e
  · exact Eventually.of_forall fun _ _ j hj => Nat.cast_injective (R := ℤ) (by
      rw [← coefficient_recordTail d hj, h, coefficient_recordTail e hj])
  · have hf := Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr h)
    have hpre := hf.preimage (Nat.cast_injective (R := ℤ)).injOn
    obtain ⟨b, hb⟩ := hpre.bddAbove
    filter_upwards [eventually_gt_atTop b] with n hn
    intro he
    exact False.elim (hn.not_ge (hb (show (recordTail d - recordTail e).IsRoot (n : ℤ)
      from by rw [Polynomial.IsRoot, Polynomial.eval_sub, eval_recordTail,
        eval_recordTail, he, sub_self])))

theorem leading_eventually {k : Type*} [Field k] (p : ℕ)
    {I : Finset ℕ} {f : ℕ → MP k} (h : ∃ i d, Active I f i d) :
    ∀ᶠ N : ℕ in atTop, ∃ i d, Leading p N I f i d := by
  classical
  let T := I.sigma fun i => (f i).support
  let value := fun a : (i : ℕ) × Exp => Index p a.1 a.2
  obtain ⟨i, d, hid⟩ := h
  have ha : (⟨i, d⟩ : (i : ℕ) × Exp) ∈ T := mem_sigma.mpr hid
  have hsep : ∀ᶠ N : ℕ in atTop, ∀ a ∈ T, ∀ b ∈ T,
      tailWt N a.2 = tailWt N b.2 → ∀ j, 0 < j → a.2 j = b.2 j :=
    (T.eventually_all).mpr fun a _ => (T.eventually_all).mpr fun b _ => separate a.2 b.2
  filter_upwards [hsep] with N hn
  obtain ⟨a, haT, hmax⟩ := T.exists_max_image value ⟨_, ha⟩
  let U := T.filter fun b => value b = value a
  let deg := fun b : (i : ℕ) × Exp => tailWt N b.2
  obtain ⟨b, hbU, hdeg⟩ :=
    U.exists_max_image deg ⟨a, mem_filter.mpr ⟨haT, rfl⟩⟩
  let V := U.filter fun c => deg c = deg b
  obtain ⟨c, hcV, hmin⟩ :=
    V.exists_min_image (fun x => x.1) ⟨b, mem_filter.mpr ⟨hbU, rfl⟩⟩
  obtain ⟨hcU, hcb⟩ := mem_filter.mp hcV
  obtain ⟨hcT, hca⟩ := mem_filter.mp hcU
  refine ⟨c.1, c.2, mem_sigma.mp hcT, ?_⟩
  intro r e hre
  let z : (i : ℕ) × Exp := ⟨r, e⟩
  have hz : z ∈ T := mem_sigma.mpr hre
  refine ⟨show value z ≤ value c by rw [hca]; exact hmax z hz, ?_⟩
  intro heq
  have hzu : z ∈ U := mem_filter.mpr ⟨hz, Eq.trans heq hca⟩
  refine ⟨show deg z ≤ deg c by rw [hcb]; exact hdeg z hzu, ?_⟩
  intro hh
  exact ⟨hn z hz c hcT hh, hmin z (mem_filter.mpr ⟨hzu, Eq.trans hh hcb⟩)⟩

end ABCHeight.InverseWitt
end

section
/-! # The chart index forced by a distinguished monomial -/

open Polynomial Filter
namespace ABCHeight.InverseWitt

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m D i : ℕ} {Q R : MP k}

/-- Each term in a layer leaves a detectable coefficient on the boundary.
An upper bound on the indices must accommodate that coefficient. -/
theorem index_floor (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ D)
    {d : Exp} (hq : d ∈ Q.support) (hi : wt p d = i) :
    (h+1)*(p^h * d h) ≤ D := by
  let A := layer p Q i
  have hs : ∀ e ∈ A.support, Fits (h+1) e :=
    fun e he => hQ e ((mem_layer _ _ _ _).mp he).1
  have hw : ∀ e ∈ A.support, wt p e = i :=
    fun e he => ((mem_layer _ _ _ _).mp he).2
  obtain ⟨Z, hz⟩ := boundary_witness hs hw ((mem_layer _ _ _ _).mpr ⟨hq, hi⟩)
  let b := i - p^h * d h
  have he : b + p^h * d h = i := Nat.sub_add_cancel (hi ▸ top_part_le p h d)
  by_contra! hh
  have hlt : (h+1)*b + D < (h+1)*i := by
    conv_rhs => rw [← he, mul_add]
    exact Nat.add_lt_add_left hh _
  have hz0 : rowPoly (plane h A Z) (h+1) ((h+1)*b) = 0 := by
    apply Polynomial.funext
    intro z
    rw [row_eval, eval_zero]
    exact (curve_order hQ hd Z z).1 _ hlt
  apply hz
  change ((plane h A Z).map (evalRingHom 0)).coeff b = 0
  rw [← row_boundary _ (h+1), hz0, coeff_zero]

end ABCHeight.InverseWitt
end

section
/-!
# The boundary plane has a prescribed nonzero coefficient

The leading coefficient in the auxiliary specialization is a single
monomial in the profile parameter. Univariate interpolation now shows
that one of the boundary planes contains this monomial on the corresponding
row. The result records both plane exponents, refining the degree bound.
-/

namespace ABCHeight.InverseWitt

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {N i : ℕ} {d : Exp}

theorem TopAt.interpolate [Infinite k] {D b : ℕ} {c : k} (hc : c ≠ 0)
    (A F : k → Polynomial k) (hA : ∀ z, TopAt (A z) D (c*z^b))
    (hF : ∀ r z, (F r).eval z = (A z).eval r) :
    ∃ r, (F r).coeff b ≠ 0 := by
  classical
  obtain ⟨s,_,hs⟩ :=
    (Set.infinite_univ : (Set.univ : Set k).Infinite).exists_subset_card_eq (D+1)
  let w (t : k) := (∏ u ∈ s.erase t, (t-u))⁻¹
  have he : C c * X^b = ∑ t ∈ s, C (w t) * F t := by
    apply Polynomial.funext
    intro z
    have hd : (A z).degree < (s.card : WithBot ℕ) := by
      refine degree_le_natDegree.trans_lt ?_
      rw [hs]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hA z).1)
    have hi : Set.InjOn (fun t : k => t) s := Set.injOn_id _
    have H := Lagrange.coeff_eq_sum hi hd
    rw [hs,Nat.add_sub_cancel] at H
    rw [eval_mul,eval_C,eval_pow,eval_X,← (hA z).2,H,eval_finsetSum]
    apply Finset.sum_congr rfl
    intro t _
    rw [eval_mul,eval_C,hF,div_eq_mul_inv,mul_comm]
  by_contra! h
  apply hc
  have hh := congrArg (fun P => (P : Polynomial k).coeff b) he
  simpa only [coeff_C_mul,coeff_X_pow_self,mul_one,finsetSum_coeff,h,mul_zero,
    Finset.sum_const_zero] using hh

def flagAxis (p N : ℕ) [Fact p.Prime] (r : k) : WittVector p k :=
  WittVector.map (evalRingHom r) (drop (endAxis p N k))

def flagPoly (p N i : ℕ) [Fact p.Prime] [CharP k p]
    (d : Exp) (P : MP k) (z : k) : Polynomial k :=
  ∑ e ∈ P.support with Index p i e = Index p i d,
    C (P.coeff e) * ∏ j ∈ e.support, arcPoly p N z j ^ e j

theorem flagPoly_eval (P : MP k) (r z : k) :
    (flagPoly p N i d P z).eval r =
      profileFun p (initial p (Index p i d) i P) (flagAxis p N r) z := by
  simp only [flagPoly,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,arcPoly_eval,
    flagAxis,profileFun,initial,selectTerms,map_sum,MvPolynomial.eval_monomial,Finsupp.prod]

theorem Leading.flag_top (hl : Leading p N I f i d) (hN : tailSize p I f N) (z : k) :
    TopAt (flagPoly p N i d (f i) z) (p^2 * tailWt N d)
      ((f i).coeff d * z^(p * tailWt p d)) := by
  let s := (f i).support.filter fun e => Index p i e = Index p i d
  let A (e : Exp) := C ((f i).coeff e) * ∏ j ∈ e.support, arcPoly p N z j ^ e j
  have ht (e : Exp) (he : e ∈ s) :
      TopAt (A e) (p^2 * tailWt N e) ((f i).coeff e * z^(p * tailWt p e)) := by
    rw [← arcPower_sum,← arcLead_prod]
    exact TopAt.monomial _ _ (fun j hj => arcPoly_top (hN i hl.1.1 e
      (mem_filter.mp he).1 j hj) z)
  have hD (e : Exp) (he : e ∈ s) : p^2 * tailWt N e ≤ p^2 * tailWt N d := by
    obtain ⟨he,hI⟩ := mem_filter.mp he
    exact Nat.mul_le_mul_left _ (((hl.2 i e ⟨hl.1.1,he⟩).2 hI).1)
  have hd : d ∈ s := mem_filter.mpr ⟨hl.1.2,rfl⟩
  change TopAt (∑ e ∈ s, A e) _ _
  refine ⟨natDegree_sum_le_of_forall_le s _ (fun e he =>
    (ht e he).1.trans (hD e he)),?_⟩
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem d hd]
  · exact (ht d hd).2
  intro e he hne
  apply coeff_eq_zero_of_natDegree_lt
  refine (ht e he).1.trans_lt (lt_of_le_of_ne (hD e he) ?_)
  intro ht'
  have hu : e ∈ s.filter fun u => p^2 * tailWt N u = p^2 * tailWt N d :=
    mem_filter.mpr ⟨he,ht'⟩
  rw [show (s.filter fun u => p^2 * tailWt N u = p^2 * tailWt N d) = _ from
    hl.tail_single,mem_singleton] at hu
  exact hne hu

variable [Infinite k] {h : ℕ} {Q : MP k}

/-- The degree comparison and the actual nonzero plane coefficient
behind it, at any selected layer. -/
theorem Leading.pivot (hl : Leading p N I (chart p h Q) i d)
    (hN : tailSize p I (chart p h Q) N)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e) :
    Index p i d + (h+1)*(p*tailWt p d) ≤ (h+1)*i ∧
    ∃ R : WittVector p k, ((plane h (layer p Q i) R).coeff (p*tailWt p d)).coeff
      ((h+1)*i - Index p i d - (h+1)*(p*tailWt p d)) ≠ 0 := by
  let D := Index p i d
  let F (r : k) := if D ≤ (h+1)*i then
    rowPoly (plane h (layer p Q i) (flagAxis p N r)) (h+1) ((h+1)*i-D) else 0
  have hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ D :=
    fun e he => (hl.2 i e ⟨hl.1.1,he⟩).1
  have he (r z : k) : (F r).eval z = (flagPoly p N i d (chart p h Q i) z).eval r := by
    rw [flagPoly_eval,← (curve_order hQ hd (flagAxis p N r) z).2]
    unfold F
    split
    · exact row_eval _ _ _ _
    · exact eval_zero
  have hc := MvPolynomial.mem_support_iff.mp hl.1.2
  obtain ⟨r,hr⟩ := TopAt.interpolate hc _ F (hl.flag_top hN) he
  unfold F at hr
  split at hr
  next hle =>
    rw [row_coeff] at hr
    split at hr
    · next hrow => exact ⟨by unfold D at *; omega,flagAxis p N r,hr⟩
    · exact (hr rfl).elim
  next => exact (hr (coeff_zero _)).elim

end ABCHeight.InverseWitt
end

section
/-!
# Integral refinement of the two endpoint bounds

The opposite degree is bounded from below using the actual last face
term. Thus the two degree allowances can be rounded down separately.
-/

namespace ABCHeight.InverseWitt

open Finset Polynomial Filter

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {I : Finset ℕ}
    {f : ℕ → MP k} {n m N i : ℕ} {d : Exp}

theorem endFactor_degree (k : Type*) [Field k] (i b : ℕ) :
    (X^i * (1+X^p)^b : Polynomial k).natDegree = i + p*b := by
  have hp := (Fact.out : p.Prime).pos
  have hc : (1 + X^p : Polynomial k).natDegree = p := by
    simpa only [C_1,add_comm] using
      (natDegree_X_pow_add_C (r := (1 : k)) (n := p))
  have hz : (1 + X^p : Polynomial k) ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hc
    omega
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hz),
    natDegree_X_pow,natDegree_pow,hc,mul_comm b p]

omit [Fact p.Prime] in
theorem Leading.endFactor_dvd (hl : Leading p N I f i d) {b : ℕ}
    (hb : ∀ u ∈ endFace p N I f i d, b ≤ u.2 0) :
    X^i * (1+X^p)^b ∣ endPoly p N I f i d := by
  apply Finset.dvd_sum
  intro u hu
  exact mul_dvd_mul (pow_dvd_pow _ (hl.endFace_data hu).1)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (hb u hu)) _)

variable [Infinite k] [CharP k p]

theorem endpoint_split_at (hn : ∀ i ∈ I, i ≤ n) (hm : Opposite p I f m)
    (hN : endSize p I f N) (hl : Leading p N I f i d) :
    ∃ a b, d 0 = a+b ∧ i+p*a ∈ I ∧ i+p*a ≤ n ∧ i+p*b ≤ m ∧
      (X^i * (1+X^p)^b ∣ endPoly p N I f i d) := by
  have hi : (⟨i,d⟩ : EndTerm) ∈ endFace p N I f i d :=
    endFace_mem.mpr ⟨⟨hl.1,rfl⟩,rfl⟩
  obtain ⟨u,hu,hmin⟩ := (endFace p N I f i d).exists_min_image
    (fun u => u.2 0) ⟨_,hi⟩
  have hdiv := hl.endFactor_dvd hmin
  have hlow := (natDegree_le_of_dvd hdiv hl.endPoly_ne).trans (hl.endPoly_upper hm hN)
  rw [endFactor_degree] at hlow
  have hmem := (endFace_mem.mp hu).1.1.1
  have hidx := (hl.endFace_data hu).2.2
  rw [Index,end_wt_split,mul_add,← add_assoc] at hidx
  have hbound : u.2 0 ≤ d 0 := hmin _ hi
  have he : i+p*(d 0-u.2 0) = u.1 := by
    apply Nat.add_right_cancel (m := p*(u.2 0))
    rw [add_assoc, ← mul_add, Nat.sub_add_cancel hbound]
    exact Nat.add_right_cancel hidx
  refine ⟨d 0-u.2 0,u.2 0,(Nat.sub_add_cancel hbound).symm,?_,?_,hlow,hdiv⟩
  · rwa [he]
  · rw [he]
    exact hn _ hmem

end ABCHeight.InverseWitt
end

section
/-!
# Separating index residue classes

The Teichmüller shift depends on x only through x^p. Every term in the
univariate opposite expression therefore has exponent congruent modulo
p to its external index. No cancellation between those classes is needed.
-/

namespace ABCHeight.InverseWitt

open Finset Polynomial WittVector

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {I : Finset ℕ}
    {f : ℕ → MP k} {m : ℕ}

omit [Fact p.Prime] in
theorem tailWt_dvd (p : ℕ) (d : Exp) : p ∣ tailWt p d := by
  apply Finset.dvd_sum
  intro j _
  change p ∣ (if j = 0 then 0 else p^j * d j)
  split
  · exact dvd_zero _
  · next hj => exact dvd_mul_of_dvd_left (dvd_pow_self _ hj) _

omit [Fact p.Prime] in
theorem wt_mod (p : ℕ) (d : Exp) : wt p d % p = d 0 % p := by
  obtain ⟨z,hz⟩ := tailWt_dvd p d
  rw [end_wt_split,hz,Nat.add_mul_mod_self_left]

def shiftPolynomial (W : WittVector p k) (P : MP k) : Polynomial k :=
  MvPolynomial.eval₂Hom C
    (WittVector.map C W + teichmuller p (X : Polynomial k)).coeff P

theorem shiftPolynomial_eval (W : WittVector p k) (P : MP k) (x : k) :
    (shiftPolynomial W P).eval x = MvPolynomial.eval (W + teichmuller p x).coeff P := by
  let φ := evalRingHom x
  have hc : φ.comp C = RingHom.id k := RingHom.ext fun t => eval_C
  have hw : WittVector.map φ (WittVector.map C W) = W := by
    ext j
    exact eval_C
  change φ (MvPolynomial.eval₂Hom C
    (WittVector.map C W + teichmuller p (X : Polynomial k)).coeff P) = _
  rw [MvPolynomial.map_eval₂Hom,hc]
  simp_rw [← WittVector.map_coeff,map_add,map_teichmuller,hw]
  rw [show φ X = x from eval_X]
  rfl

theorem shiftPolynomial_gap (W : WittVector p k) (P : MP k) (i j : ℕ)
    (hj : i % p ≠ j % p) :
    (X^i * expand k p (shiftPolynomial W P)).coeff j = 0 := by
  rw [coeff_X_pow_mul']
  split
  · next hi =>
    rw [coeff_expand (Fact.out : p.Prime).pos]
    apply ite_eq_right
    rintro ⟨z,hz⟩
    have he : j = i+p*z := by rw [← hz,Nat.add_sub_of_le hi]
    exact hj (by rw [he,Nat.add_mul_mod_self_left])
  · rfl

/-- A residue class can be taken separately in the opposite condition. -/
theorem Opposite.residue [Infinite k] (hm : Opposite p I f m) (r : ℕ) :
    Opposite p (I.filter fun i => i%p = r) f m := by
  intro W
  let A (i : ℕ) := X^i * expand k p (shiftPolynomial W (f i))
  have hA (i : ℕ) (x : k) :
      (A i).eval x = x^i * MvPolynomial.eval (W + teichmuller p (x^p)).coeff (f i) := by
    rw [show A i = _ from rfl,eval_mul,eval_pow,eval_X,expand_eq_comp_X_pow,Polynomial.eval_comp,
      eval_pow,eval_X,shiftPolynomial_eval]
  obtain ⟨P,hP,hval⟩ := hm W
  have hf : P = ∑ i ∈ I, A i := by
    apply Polynomial.funext
    intro x
    simp only [hval,eval_finsetSum,hA]
  refine ⟨∑ i ∈ I with i%p = r, A i, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [finsetSum_coeff]
    by_cases h : j%p = r
    · have hzero := coeff_eq_zero_of_natDegree_lt (hP.trans_lt hj)
      rw [hf,finsetSum_coeff] at hzero
      refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) hzero
      intro i hi hne
      exact shiftPolynomial_gap W (f i) i j (fun he => hne (mem_filter.mpr ⟨hi,he.trans h⟩))
    · apply Finset.sum_eq_zero
      intro i hi
      have hh := (mem_filter.mp hi).2
      exact shiftPolynomial_gap W (f i) i j (fun he => h (he.symm.trans hh))
  · intro x
    simp only [eval_finsetSum,hA]

end ABCHeight.InverseWitt
end

section
/-!
# Sharp top degree with separate integral allowances

Every term of a nonzero layer belongs to a residue class that is visible
in the two endpoint bounds. The index of the smallest member on the
leading face of this class has the same residue. The two degree budgets
can therefore be rounded down separately after subtraction of that residue.
-/

namespace ABCHeight.InverseWitt

open Finset Polynomial Filter

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m : ℕ} {Q R : MP k} {z : Exp}

/-- No nonzero layer vanishes identically in the chart. -/
theorem chart_nonempty (hQ : ∀ e ∈ Q.support, Fits (h+1) e) (hz : z ∈ Q.support) :
    (chart p h Q (wt p z)).support.Nonempty := by
  let i := wt p z
  let A := layer p Q i
  have hs : ∀ e ∈ A.support, Fits (h+1) e :=
    fun e he => hQ _ ((mem_layer _ _ _ _).mp he).1
  have hw : ∀ e ∈ A.support, wt p e = i :=
    fun e he => ((mem_layer _ _ _ _).mp he).2
  obtain ⟨Z,hZ⟩ := boundary_witness hs hw ((mem_layer _ _ _ _).mpr ⟨hz,rfl⟩)
  by_contra ht
  have hempty : (chart p h Q i).support = ∅ := not_nonempty_iff_eq_empty.mp ht
  have hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ 0 :=
    fun e he => False.elim (ht ⟨e,he⟩)
  have hlo := index_floor hQ hd hz rfl
  have ht0 : p^h * z h = 0 := by
    by_contra! hne
    exact (Nat.not_lt_of_ge hlo) (Nat.mul_pos (Nat.succ_pos h) (Nat.pos_of_ne_zero hne))
  have hz0 : rowPoly (plane h A Z) (h+1) ((h+1)*i) = 0 := by
    apply Polynomial.funext
    intro x
    rw [row_eval,eval_zero]
    simpa only [Nat.zero_le,ite_true,Nat.sub_zero,profileFun,initial,selectTerms,hempty,
      filter_empty,sum_empty,map_zero] using (curve_order hQ hd Z x).2
  apply hZ
  rw [ht0,Nat.sub_zero,← row_boundary _ (h+1),hz0,coeff_zero]

/-- Every separated leading index satisfies the unrounded lower bounds. -/
lemma flag_lower {D i B K : ℕ} (htop : (h+1)*K ≤ D)
    (hpiv : D+(h+1)*B ≤ (h+1)*i) : K+B ≤ i := by
  apply (mul_le_mul_iff_right₀ (Nat.succ_pos h)).mp
  rw [mul_add]
  exact (Nat.add_le_add_right htop _).trans hpiv

def residueIndex (p : ℕ) (Q : MP k) (z : Exp) :=
  (weights p Q).filter fun i => i%p = z 0%p

/-- All information needed from the choice of a leading pair. -/
structure Flag (p : ℕ) [Fact p.Prime] [CharP k p] (h n m : ℕ) (Q : MP k) (z : Exp)
    (N i : ℕ) (d : Exp) : Prop where
  fits : ∀ e ∈ Q.support, Fits (h+1) e
  small : ∀ i ∈ residueIndex p Q z, i ≤ n
  other : Opposite p (residueIndex p Q z) (chart p h Q) m
  lead : Leading p N (residueIndex p Q z) (chart p h Q) i d
  endSize : endSize p (residueIndex p Q z) (chart p h Q) N
  tailSize : tailSize p (residueIndex p Q z) (chart p h Q) N
  lower : (h+1)*(p^h * z h) ≤ Index p i d

theorem flag_exists (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support) :
    ∃ N i d, Flag p h n m Q z N i d := by
  let I := residueIndex p Q z
  let f := chart p h Q
  have hw : ∀ i ∈ I, i ≤ n := fun i hi => weights_le hn i (mem_filter.mp hi).1
  have ho : Opposite p I f m := (chart_opposite hQ hm he).residue (z 0%p)
  have hi : wt p z ∈ I := mem_filter.mpr ⟨mem_image_of_mem _ hz,wt_mod p z⟩
  obtain ⟨a,ha⟩ := chart_nonempty (p := p) hQ hz
  have hl := leading_eventually (I := I) (f := f) p ⟨wt p z,a,hi,ha⟩
  obtain ⟨N,⟨i,d,hlead⟩,hend,htail⟩ :=
    (hl.and ((endSize_eventually p I f).and (tailSize_eventually p I f))).exists
  refine ⟨N,i,d,hQ,hw,ho,hlead,hend,htail,?_⟩
  exact index_floor hQ (fun e he' => (hlead.2 _ e ⟨hi,he'⟩).1) hz rfl

variable {N i : ℕ} {d : Exp}

omit [Infinite k] in
lemma Flag.residue (F : Flag p h n m Q z N i d) : i%p = z 0%p :=
  (mem_filter.mp F.lead.1.1).2

lemma Flag.leIndex (F : Flag p h n m Q z N i d) :
    p^h*z h+p*tailWt p d ≤ i :=
  flag_lower F.lower (F.lead.pivot F.tailSize F.fits).1

lemma Flag.witness (F : Flag p h n m Q z N i d) {K : ℕ} (hK : p*K ≤ p^h*z h) :
    ∃ a b : ℕ, K ≤ a ∧ K ≤ b ∧ (h+2)*K ≤ a+b ∧
      z 0%p+p*a ≤ n ∧ z 0%p+p*b ≤ m := by
  obtain ⟨a,b,hd,_,ha,hb,_⟩ := endpoint_split_at F.small F.other F.endSize F.lead
  have hp := (Fact.out : p.Prime).pos
  have h1 : (h+1)*K ≤ Index p i d / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_assoc,mul_comm K p]
    exact (Nat.mul_le_mul_left _ hK).trans F.lower
  have h2 : K + tailWt p d ≤ i/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm,mul_add]
    exact (Nat.add_le_add_right hK _).trans F.leIndex
  rw [Index,Nat.add_mul_div_left _ _ hp,end_wt_split,hd] at h1
  refine ⟨i/p+a,i/p+b,by omega,by omega,?_,?_,?_⟩
  · rw [show h+2 = (h+1)+1 from rfl,add_mul,one_mul]
    omega
  · rwa [← F.residue,mul_add,← add_assoc,Nat.mod_add_div]
  · rwa [← F.residue,mul_add,← add_assoc,Nat.mod_add_div]

/-- The non-leading residue of a term is paid on both sides, and the two
remaining degrees are rounded down separately. -/
theorem sharp_residue (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support)
    (hh : 0 < h) :
    let r := z 0 % p
    let K := p^(h-1)*z h
    r+p*K ≤ n ∧ r+p*K ≤ m ∧
    (h+2)*K ≤ (n-r)/p + (m-r)/p ∧
    (h+2)*(p^h*z h) + 2*r ≤ n+m := by
  obtain ⟨N,i,d,F⟩ := flag_exists hQ hn hm he hz
  let K := p^(h-1)*z h
  have hK : p*K = p^h*z h := by
    unfold K
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
  obtain ⟨a,b,ha,hb,hc,hn',hm'⟩ := F.witness hK.le
  have hp := (Fact.out : p.Prime).pos
  dsimp only
  refine ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left p ha) _).trans hn',
    (Nat.add_le_add_left (Nat.mul_le_mul_left p hb) _).trans hm',?_,?_⟩
  · refine hc.trans (Nat.add_le_add ?_ ?_)
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm]
      omega
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm]
      omega
  · have hh' := Nat.mul_le_mul_left p hc
    rw [mul_add,mul_left_comm,hK] at hh'
    omega

end ABCHeight.InverseWitt
end
