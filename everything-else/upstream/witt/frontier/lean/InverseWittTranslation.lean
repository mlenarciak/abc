import InverseWittConstruction

noncomputable section

section
/-! # Evaluation on an affine path in Witt coordinates -/

namespace ABCHeight.InverseWitt

open Finset WittVector Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

def scalarSeries (p : ℕ) (Q : MP k) (v : ℕ → k) : Polynomial k :=
  ∑ i ∈ weights p Q, C (MvPolynomial.eval v (layer p Q i)) * X^i

lemma scalarSeries_eval (Q : MP k) (Z : WittVector p k) (t : k) :
    (scalarSeries p Q Z.coeff).eval t =
      MvPolynomial.eval (teichmuller p t * Z).coeff Q := by
  rw [scalarSeries,eval_finsetSum,expand_scale]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm]

lemma layer_none (p i : ℕ) (Q : MP k) (hi : i ∉ weights p Q) :
    layer p Q i = 0 := by
  apply MvPolynomial.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hd,hwt⟩ := (mem_layer p Q i d).mp hd
  exact hi (mem_image.mpr ⟨d,hd,hwt⟩)

lemma weightedSeries_coeff (p i : ℕ) (Q : MP k) (g : MP k → k) (hg : g 0 = 0) :
    (∑ j ∈ weights p Q, C (g (layer p Q j))*X^j).coeff i = g (layer p Q i) := by
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
  · intro hi
    rw [coeff_C_mul_X_pow,ite_eq_left rfl,layer_none p i Q hi,hg]

lemma scalarSeries_coeff (p i : ℕ) (Q : MP k) (v : ℕ → k) :
    (scalarSeries p Q v).coeff i = MvPolynomial.eval v (layer p Q i) :=
  weightedSeries_coeff _ _ _ _ (map_zero _)

end ABCHeight.InverseWitt
end

section
/-! # Recovering the bounded opposite polynomial after division by the residue -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial WittVector Mesh
variable {k : Type*} [Field k] {p b h r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k] {P Q R : MP k}

omit [Infinite k] in
lemma B_onto (Z : WittVector p k) (hz : Z.coeff 0 = 1) :
    ∃ W, Z = B W := by
  let U := WittVector.mkUnit (a := 1) (A := Z) hz
  let V : WittVector p k := ↑U⁻¹
  have he : Z * V = 1 := Units.mul_inv U
  have h0 := congrArg (constantCoeff : WittVector p k →+* k) he
  rw [map_mul,map_one] at h0
  change Z.coeff 0 * V.coeff 0 = 1 at h0
  rw [hz,one_mul] at h0
  have h1 : (1 - V).coeff 0 = 0 := by
    change (constantCoeff : WittVector p k →+* k) (1 - V) = 0
    rw [map_sub,map_one]
    exact sub_eq_zero.mpr h0.symm
  refine ⟨drop (1-V), B_unique _ _ ?_⟩
  rw [V_drop _ h1,sub_sub_cancel,he]

omit [Infinite k] in
lemma B_scale (Z : WittVector p k) (hz : Z.coeff 0 ≠ 0) :
    ∃ (W : WittVector p k) (x : k), Z = teichmuller p x * (-B W) := by
  let x := -Z.coeff 0
  have hx : x ≠ 0 := neg_ne_zero.mpr hz
  have he : (teichmuller p x⁻¹ * (-Z)).coeff 0 = 1 := by
    rw [scale_coeff,pow_zero,pow_one,
      show (-Z).coeff 0 = -Z.coeff 0 from map_neg (constantCoeff : WittVector p k →+* k) Z]
    exact inv_mul_cancel₀ hx
  obtain ⟨W,hW⟩ := B_onto _ he
  refine ⟨W,x,?_⟩
  rw [← hW,mul_neg _ Z,neg_neg,← mul_assoc,← map_mul,mul_inv_cancel₀ hx,map_one,one_mul]

lemma recover (hQ : ∀ e ∈ Q.support, Fits (h+1) e) :
    ∃ R : MP k, (∀ e ∈ R.support, Fits (h+1) e) ∧ OnInverse p Q R := by
  let F : ℕ → MP k := fun j => inverseTerm p j 1
  refine ⟨trim (h+1) (eval₂Hom C F Q), fun _ he => mem_trim _ _ he,?_⟩
  intro Z T he
  rw [eval_trim,eval_comp]
  apply eval_same hQ
  intro j hj
  let f : ℕ → k := fun i => if i < h+1 then T.coeff i else 0
  have hv : eval f (F j) = eval T.coeff (F j) := by
    apply eval_same (h := j+1) (fun _ hw => inverseTerm_fits j 1 hw)
    intro l hl
    exact ite_eq_left (by omega)
  change Z.coeff j = eval f (F j)
  rw [hv,inverseTerm_eval,pow_one]
  exact (inverseSum_coeff Z T he j).symm

lemma opposite_box (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hm : Opposite p (weights p Q) (chart p h Q) m) :
    ∃ R : MP k, Box (h+1) p m R ∧ OnInverse p Q R := by
  obtain ⟨R,hR,he⟩ := recover (p := p) hQ
  refine ⟨R,?_,he⟩
  intro e he'
  refine ⟨hR _ he',?_⟩
  by_contra! hle
  let i := wt p e
  have hzero (W : WittVector p k) : eval (-B W).coeff (layer p R i) = 0 := by
    obtain ⟨L,hL,hval⟩ := hm W
    have hu : scalarSeries p R (-B W).coeff = L := by
      apply Polynomial.funext
      intro x
      rw [hval,scalarSeries_eval,mul_neg,← he _ _ (reciprocal x W),expand_scale]
      exact Finset.sum_congr rfl fun j _ => by rw [chart_eval hQ]
    rw [← scalarSeries_coeff,hu]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hL.trans_lt hle)
  have ht : X 0 * layer p R i = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul,eval_X,map_zero]
    by_cases hz : v 0 = 0
    · rw [hz,zero_mul]
    obtain ⟨W,x,hw⟩ := B_scale (WittVector.mk p v) hz
    change v 0 * eval (WittVector.mk p v).coeff (layer p R i) = 0
    rw [hw,layer_scale,hzero,mul_zero,mul_zero]
  have hw := (mem_layer p R i e).mpr ⟨he',rfl⟩
  rw [(mul_eq_zero.mp ht).resolve_left (X_ne_zero _),support_zero] at hw
  exact Finset.notMem_empty _ hw

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # The constant group action on inverse polynomials preserves both weight boxes -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial WittVector Mesh Finset
variable {k : Type*} [Field k] {p b L r n m : ℕ} {P Q R : MP k}

lemma box_sum {ι : Type*} {s : Finset ι} {f : ι → MP k}
    (h : ∀ i ∈ s, Box L p n (f i)) : Box L p n (∑ i ∈ s, f i) :=
  (Spine.Charged.sum (fun i hi => Spine.from_box (h i hi) (by omega : 0+n ≤ n))).box

lemma box_prod {ι : Type*} (s : Finset ι) {f : ι → MP k} {g : ι → ℕ}
    (h : ∀ i, Box L p (g i) (f i)) :
    Box L p (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact Box.one p
  | @insert a s ha ih => rw [prod_insert ha,sum_insert ha]; exact (h a).mul ih

lemma box_substitution (hP : Box L p n P) (F : ℕ → MP k)
    (hF : ∀ i, Box L p (p^i) (F i)) : Box L p n (eval₂Hom C F P) := by
  have he : P = ∑ e ∈ P.support, monomial e (P.coeff e) := by
    change P = selectTerms P P.support
    ext e
    rw [coeff_selectTerms]
    split
    · rfl
    · exact notMem_support_iff.mp ‹e ∉ P.support›
  conv => rhs; rw [he,map_sum]
  apply box_sum
  intro e he
  rw [eval₂Hom_monomial,Finsupp.prod]
  have hw := box_prod e.support (fun i => (hF i).pow (e i))
  have hs := (Box.const p (P.coeff e)).mul hw
  rw [zero_add] at hs
  exact hs.mono (hP _ he).2

variable [Fact p.Prime] [CharP k p] [Infinite k]

def move {A : Type*} [CommRing A] (C Z : WittVector p A) : WittVector p A :=
  Z + C + p*Z*C

def act (L : ℕ) (D : WittVector p k) (P : MP k) : MP k :=
  eval₂Hom C (move (WittVector.map C D) (point p L k)).coeff P

lemma act_box (hP : Box L p n P) (D : WittVector p k) :
    Box L p n (act L D P) := by
  have hw : Mesh.Small L 0 (WittVector.map (C : k →+* MP k) D) := by
    intro i
    rw [WittVector.map_coeff,zero_mul]
    exact Box.const _ _
  have hs := point_small (p := p) (L := L) (k := k)
  have hc : Mesh.Small L 1 (move (WittVector.map C D) (point p L k)) := by
    have hu := ((Mesh.Small.nat p).mul hs).mul hw
    exact (hs.add (hw.mono (by decide : 0 ≤ 1))).add (by simpa using hu)
  exact box_substitution hP _ (fun i => by simpa using hc i)

omit [CharP k p] [Infinite k] in
lemma act_eval (hP : Box L p n P) (D Z : WittVector p k) :
    eval Z.coeff (act L D P) = eval (move D Z).coeff P := by
  rw [act,eval_comp]
  have hh : WittVector.map (eval Z.coeff) (WittVector.map C D) = D := by
    ext1 j
    exact eval_C _
  apply eval_same (fun _ h => (hP _ h).1)
  intro j hj
  rw [← WittVector.map_coeff,move,map_add,map_add,map_mul,map_mul,map_natCast,
    hh,read_point]
  have hw : truncate L (move D (init L Z)) = truncate L (move D Z) := by
    simp only [move,map_add,map_mul,truncate_init]
  exact congrArg (fun U : TruncatedWittVector p L k => U.coeff ⟨j,hj⟩) hw

omit [CharP k p] [Infinite k] in
lemma act_inverse (hP : Box L p n P) (hR : Box L p m R)
    (he : OnInverse p P R) {D E : WittVector p k} (hd : move D E = 0) :
    OnInverse p (act L D P) (act L E R) := by
  intro Z T h
  rw [act_eval hP,act_eval hR]
  apply he
  unfold move at *
  linear_combination (1+p*(E+D+p*E*D))*h + hd

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # The polynomial in a single coordinate and its coefficients -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial Finset
variable {k : Type*} [Field k] {b h n : ℕ} {P Q : MP k}

def update (v : ℕ → k) (h : ℕ) (x : k) : ℕ → k := fun i => if i=h then x else v i

def piece (h b : ℕ) (P : MP k) : MP k :=
  selectTerms P (P.support.filter fun e => e h = b)

def axis (h : ℕ) (P : MP k) (v : ℕ → k) : Polynomial k :=
  ∑ e ∈ P.support,
    Polynomial.C (P.coeff e * ∏ j ∈ e.support, (update v h 1 j) ^ e j) *
      Polynomial.X ^ (e h)

def slice (h b : ℕ) (P : MP k) : MP k :=
  eval₂Hom C (fun i => if i=h then 1 else X i) (piece h b P)

lemma piece_mem (e : Exp) : e ∈ (piece h b P).support ↔ e ∈ P.support ∧ e h = b := by
  rw [piece,mem_selectTerms,mem_filter]
  exact ⟨fun h => h.1,fun h => ⟨h,h.1⟩⟩

lemma product_split (e : Exp) (h : ℕ) (v : ℕ → k) (x : k) :
    (∏ j ∈ e.support, update v h x j ^ e j) =
      (∏ j ∈ e.support, update v h 1 j ^ e j) * x ^ (e h) := by
  have he (j : ℕ) : update v h x j ^ e j =
      (update v h 1 j ^ e j) * (if j=h then x ^ e h else 1) := by
    by_cases hj : j=h
    · simp [hj,update]
    · simp [hj,update]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
  split
  · rfl
  · next hn =>
    rw [Finsupp.notMem_support_iff.mp hn,pow_zero]

lemma axis_eval (h : ℕ) (P : MP k) (v : ℕ → k) (x : k) :
    (axis h P v).eval x = eval (update v h x) P := by
  rw [axis,Polynomial.eval_finsetSum,eval_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,product_split e h v x,mul_assoc]

lemma axis_coeff (h b : ℕ) (P : MP k) (v : ℕ → k) :
    (axis h P v).coeff b = eval v (slice h b P) := by
  have he : (fun i => eval v (if i=h then 1 else X i)) = update v h 1 := by
    funext j
    by_cases hj : j=h <;> simp [update,hj]
  rw [axis,Polynomial.finsetSum_coeff,slice,eval_comp,he,piece,selectTerms,
    map_sum,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow,eval_monomial,Finsupp.prod]
  simp only [eq_comm]

lemma piece_eval (h b : ℕ) (P : MP k) (v : ℕ → k) :
    eval v (piece h b P) = (axis h P v).coeff b * v h ^ b := by
  have he : update v h (v h) = v := by
    funext j
    by_cases hj : j=h <;> simp [update,hj]
  rw [piece,selectTerms,map_sum,sum_filter,axis,Polynomial.finsetSum_coeff,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow,eval_monomial,Finsupp.prod]
  simp only [eq_comm (a := b)]
  split
  · next hb =>
    have hp := product_split e h v (v h)
    rw [he,hb] at hp
    rw [hp,mul_assoc]
  · rw [zero_mul]

lemma axis_bound (hh : ∀ e ∈ P.support, e h ≤ n) (v : ℕ → k) :
    (axis h P v).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [Polynomial.natDegree_X_pow]; exact hh _ he)

variable [Infinite k]

lemma axis_forces {e : Exp} (he : e ∈ P.support) :
    ∃ v, (axis h P v).coeff (e h) ≠ 0 := by
  by_contra! heq
  have hz : piece h (e h) P = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [piece_eval,heq v,zero_mul,map_zero]
  have hw := (piece_mem (P := P) (h := h) (b := e h) e).mpr ⟨he,rfl⟩
  rw [hz,support_zero] at hw
  exact notMem_empty _ hw

lemma axis_forces_le (H : ∀ v, (axis h P v).natDegree ≤ n)
    (e : Exp) (he : e ∈ P.support) : e h ≤ n := by
  obtain ⟨v,hv⟩ := axis_forces (h := h) he
  exact (Polynomial.le_natDegree_of_ne_zero hv).trans (H v)

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # Triangular movement on the unit group and exact leading coefficient transport -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial WittVector Mesh
variable {k : Type*} [Field k] {p b j h n : ℕ} {P Q : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

omit [Infinite k] in
lemma move_diff (D W Z : WittVector p k) (t : ℕ)
    (h : ∀ i < t, W.coeff i = Z.coeff i) :
    (move D W).coeff t - (move D Z).coeff t = W.coeff t - Z.coeff t := by
  let V := 1 + p*D
  have hv : V.coeff 0 = 1 := by
    change (constantCoeff : WittVector p k →+* k) (1+p*D) = 1
    rw [map_add,map_one,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,add_zero]
  have hw := sub_low_zero W Z t h
  have hh : move D W - move D Z = (W-Z)*V := by
    unfold move V
    ring
  have hl : ∀ i < t, (move D W).coeff i = (move D Z).coeff i := by
    apply low_eq_of_sub_zero
    rw [hh]
    intro i hi
    rw [mul_lead_coeff _ _ _ (fun j hj => hw j (lt_trans hj hi)) hv,hw i hi]
  rw [← sub_coeff_eq _ _ _ hl,hh,mul_lead_coeff _ _ _ hw hv,sub_coeff_eq _ _ _ h]

omit [Infinite k] in
lemma move_slot (v : ℕ → k) (h : ℕ) (u : k) :
    ∀ i < h+1, (move (singleSlot p h u) (WittVector.mk p v)).coeff i =
        update v h (v h + u) i := by
  let D := singleSlot p h u
  let W := WittVector.mk p v
  intro i hi
  have hl (j : ℕ) (hj : j < i) : D.coeff j = (0 : WittVector p k).coeff j := by
    unfold D; rw [singleSlot,coeff_mk,ite_eq_right (by omega : j ≠ h),WittVector.zero_coeff]
  have he := move_diff W D 0 i hl
  have ha : move W D = move D W := by unfold move; ring
  have hb : move W 0 = W := by simp [move]
  rw [ha,hb,zero_coeff,sub_zero] at he
  rw [sub_eq_iff_eq_add.mp he]
  change (if i=h then u else 0)+v i = _
  by_cases hh : i=h
  · simp [update,hh,add_comm]
  · simp [update,hh]

omit [Infinite k] in
lemma move_last (v : ℕ → k) (D : WittVector p k) (h : ℕ) (u : k) :
    ∀ i < h+1, (move D (WittVector.mk p (update v h u))).coeff i =
        update (move D (WittVector.mk p v)).coeff h
          (u+((move D (WittVector.mk p v)).coeff h-v h)) i := by
  intro i hi
  have hl (j : ℕ) (hj : j < i) :
      (WittVector.mk p (update v h u)).coeff j = (WittVector.mk p v).coeff j :=
    ite_eq_right (by omega : j ≠ h)
  have he := move_diff D _ _ i hl
  rw [coeff_mk,coeff_mk,update] at he
  rw [sub_eq_iff_eq_add.mp he,update]
  by_cases hh : i=h
  · simp only [hh,ite_true]; ring
  · simp [hh]

lemma act_axis (H : Box (h+1) p n P) (D : WittVector p k) (v : ℕ → k) :
    axis h (act (h+1) D P) v =
      Polynomial.taylor ((move D (WittVector.mk p v)).coeff h - v h)
        (axis h P (move D (WittVector.mk p v)).coeff) := by
  apply Polynomial.funext
  intro x
  rw [axis_eval,Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,axis_eval]
  change eval (WittVector.mk p (update v h x)).coeff _ = _
  rw [act_eval H]
  exact eval_same (fun _ hw => (H _ hw).1) (move_last v D h x)

lemma axis_sub (P Q : MP k) (h : ℕ) (v : ℕ → k) :
    axis h (P-Q) v = axis h P v - axis h Q v := by
  apply Polynomial.funext
  intro x
  rw [axis_eval,Polynomial.eval_sub,axis_eval,axis_eval,map_sub]

omit [Infinite k] in
lemma taylor_top {L : Polynomial k} (H : L.natDegree ≤ b) (x : k) :
    (Polynomial.taylor x L).coeff b = L.coeff b := by
  rcases H.eq_or_lt with he|hl
  · rw [← he,Polynomial.coeff_taylor_natDegree,Polynomial.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Polynomial.natDegree_taylor])]

lemma move_slice (H : Box (h+1) p n P) (D : WittVector p k) (v : ℕ → k)
    (hb : ∀ e ∈ P.support, e h ≤ b) :
    eval v (slice h b (act (h+1) D P)) = eval (move D (WittVector.mk p v)).coeff (slice h b P) := by
  rw [← axis_coeff,← axis_coeff,act_axis H,taylor_top (axis_bound hb _)]

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # Finite differences of a highest coefficient at one lower coordinate -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial WittVector Mesh
variable {k : Type*} [Field k] {p b j h n m : ℕ} {P Q R : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

def Local (j : ℕ) (Q : MP k) : Prop :=
  ∀ v w : ℕ → k, (∀ i < j, v i = w i) → eval v Q = eval w Q

def Varies (j n : ℕ) (Q : MP k) : Prop :=
  ∀ v, (axis j Q v).natDegree ≤ n

def Admissible (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    (h b n m : ℕ) (P : MP k) : Prop :=
  Box (h+1) p n P ∧ (∃ R : MP k, Box (h+1) p m R ∧ OnInverse p P R) ∧
    (∀ e ∈ P.support, e h ≤ b) ∧ ∃ v, eval v (slice h b P) ≠ 0

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma slice_local (H : Box (h+1) p n P) (b : ℕ) : Local h (slice h b P) := by
  intro v w hlow
  rw [slice,eval_comp,eval_comp]
  apply eval_same (h := h+1)
    (fun e he => (H _ ((piece_mem _).mp he).1).1)
  intro i hi
  by_cases he : i=h
  · simp [he]
  · simp [he,hlow i (by omega)]

omit [Infinite k] in
lemma inverse_move (D : WittVector p k) : ∃ E, move D E = 0 := by
  let W := -WittVector.frobenius D
  have hh : B W * (1+p*D) = 1 := by
    have H := B_mul W
    unfold W at H
    rw [map_neg,sub_neg_eq_add,verschiebung_frobenius,mul_comm D] at H
    exact H
  refine ⟨-D*B W,?_⟩
  unfold move
  linear_combination -D * hh

lemma Admissible.difference (H : Admissible k p h b n m P)
    (D : WittVector p k)
    (hv : ∃ v, eval (move D (WittVector.mk p v)).coeff (slice h b P) ≠
      eval v (slice h b P)) :
    Admissible k p h b n m (act (h+1) D P - P) := by
  obtain ⟨hP,⟨R,hR,he⟩,hb,_⟩ := H
  refine ⟨(act_box hP D).sub hP,?_,?_,?_⟩
  · obtain ⟨E,hE⟩ := inverse_move D
    refine ⟨_,(act_box hR E).sub hR,?_⟩
    intro Z T h
    rw [map_sub,map_sub,act_inverse hP hR he hE Z T h,he Z T h]
  · apply axis_forces_le
    intro v
    rw [axis_sub,act_axis hP]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_taylor]
      exact axis_bound hb _
    · exact axis_bound hb _
  · obtain ⟨v,hv⟩ := hv
    refine ⟨v,?_⟩
    rw [← axis_coeff,axis_sub,Polynomial.coeff_sub,axis_coeff,axis_coeff,
      move_slice hP D v hb]
    exact sub_ne_zero.mpr hv

lemma Admissible.slot_eval (H : Admissible k p h b n m P)
    (hl : Local (j+1) (slice h b P)) (t : k) (v : ℕ → k) :
    eval v (slice h b (act (h+1) (singleSlot p j t) P - P)) =
      eval (update v j (v j+t)) (slice h b P) - eval v (slice h b P) := by
  rw [← axis_coeff,axis_sub,Polynomial.coeff_sub,axis_coeff,axis_coeff,
    move_slice H.1 _ _ H.2.2.1,hl _ _ (move_slot v j t)]

lemma Admissible.slot_axis (H : Admissible k p h b n m P)
    (hl : Local (j+1) (slice h b P)) (t : k) (v : ℕ → k) :
    axis j (slice h b (act (h+1) (singleSlot p j t) P - P)) v =
      Polynomial.taylor t (axis j (slice h b P) v) - axis j (slice h b P) v := by
  apply Polynomial.funext
  intro x
  rw [axis_eval,H.slot_eval hl,Polynomial.eval_sub,Polynomial.taylor_apply,
    Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    axis_eval,axis_eval]
  congr 3
  funext i
  by_cases hi : i=j <;> simp [update,hi]

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # Elimination of arbitrary dependence of the highest coefficient -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial WittVector Mesh Finset
variable {k : Type*} [Field k] {p b j h n m d : ℕ} {P Q : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

omit [Infinite k] in
lemma varies_exists (P : MP k) (j : ℕ) : ∃ d, Varies j d P := by
  refine ⟨∑ e ∈ P.support, e j, fun v => axis_bound ?_ v⟩
  intro e he
  exact single_le_sum (f := fun t => t j) (fun _ _ => Nat.zero_le _) he

omit [Infinite k] in
lemma taylor_drop {L : Polynomial k} (H : L.natDegree ≤ d) (t : k) :
    (Polynomial.taylor t L - L).natDegree ≤ d-1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Polynomial.coeff_sub,taylor_top (H.trans (by omega)),sub_self]

omit [Infinite k] in
lemma Varies.pos (H : Varies j d P) (hl : Local (j+1) P)
    (u : k) (v : ℕ → k)
    (hne : eval (update v j (v j+u)) P ≠ eval v P) :
    0 < d := by
  by_contra! h
  have he := taylor_drop (H v) u
  have hz : Polynomial.taylor u (axis j P v) = axis j P v := by
    ext i
    by_cases hi : i=0
    · subst i
      exact taylor_top ((H v).trans h) _
    · have ht := Polynomial.coeff_eq_zero_of_natDegree_lt
        (he.trans_lt (by omega : d-1 < i))
      rwa [Polynomial.coeff_sub,sub_eq_zero] at ht
  apply hne
  have hx := congrArg (Polynomial.eval (v j)) hz
  rw [Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,axis_eval,axis_eval] at hx
  exact hx.trans (hl _ _ fun i _ => by by_cases hi : i=j <;> simp [hi,update])

omit [Infinite k] in
lemma Local.witness (hl : Local (j+1) P) (hn : ¬ Local j P) :
    ∃ (u : k) (v : ℕ → k), eval (update v j (v j+u)) P ≠ eval v P := by
  unfold Local at hn
  push Not at hn
  obtain ⟨v,w,he,hn⟩ := hn
  refine ⟨w j-v j,v,fun ht => hn (ht.symm.trans (hl _ _ ?_))⟩
  intro i hi
  by_cases hu : i=j
  · simp [hu,update]
  · simpa only [update,ite_eq_right hu] using he i (by omega)

lemma descend (H : ∃ P : MP k, Admissible k p h b n m P ∧ Local (j+1) (slice h b P)) :
    ∃ P : MP k, Admissible k p h b n m P ∧ Local j (slice h b P) := by
  classical
  have HH : ∃ d, ∃ P : MP k, Admissible k p h b n m P ∧ Local (j+1) (slice h b P) ∧
        Varies j d (slice h b P) := by
    obtain ⟨P,hP,hL⟩ := H
    obtain ⟨d,hd⟩ := varies_exists (slice h b P) j
    exact ⟨d,P,hP,hL,hd⟩
  let d := Nat.find HH
  obtain ⟨P,hP,hL,hD⟩ := Nat.find_spec HH
  change Varies j d (slice h b P) at hD
  refine ⟨P,hP,?_⟩
  by_contra hbad
  obtain ⟨u,v,hv⟩ := hL.witness hbad
  have hd := hD.pos hL u v hv
  let T := singleSlot p j u
  have hw : Admissible k p h b n m (act (h+1) T P - P) := by
    apply hP.difference
    refine ⟨v,?_⟩
    rw [hL _ _ (move_slot v j u)]
    exact hv
  have hL' : Local (j+1) (slice h b (act (h+1) T P - P)) := by
    intro w z he
    rw [hP.slot_eval hL,hP.slot_eval hL,hL _ _ he]
    apply congrArg (fun t => t - eval z (slice h b P))
    apply hL
    intro i hi
    simp [update,he i hi,he j (by omega)]
  have hD' : Varies j (d-1) (slice h b (act (h+1) T P - P)) := by
    intro w
    rw [hP.slot_axis hL]
    exact taylor_drop (hD _) _
  have hx : d ≤ d-1 := Nat.find_min' HH ⟨_,hw,hL',hD'⟩
  omega

theorem normalize (H : Admissible k p h b n m P) :
    ∃ Q : MP k, Admissible k p h b n m Q ∧ Local 0 (slice h b Q) := by
  have he (j : ℕ) : (∃ Q : MP k, Admissible k p h b n m Q ∧ Local j (slice h b Q)) →
       ∃ Q : MP k, Admissible k p h b n m Q ∧ Local 0 (slice h b Q) := by
    induction j with
    | zero => exact id
    | succ j ih => exact fun hh => ih (descend hh)
  exact he h ⟨P,H,slice_local H.1 b⟩

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # A single highest monomial, isolated at its own weight -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial Finset Mesh
variable {k : Type*} [Field k] {p b h n m : ℕ} {P Q : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

def Pure (h b : ℕ) (Q : MP k) : Prop :=
  Finsupp.single h b ∈ Q.support ∧
  ∀ e ∈ Q.support, b ≤ e h → e = Finsupp.single h b

omit [CharP k p] in
lemma pure_of_constant (H : Admissible k p h b n m P) (hl : Local 0 (slice h b P)) :
    Pure h b P := by
  obtain ⟨v,hv⟩ := H.2.2.2
  let c := eval v (slice h b P)
  have he : piece h b P = monomial (Finsupp.single h b) c := by
    apply MvPolynomial.funext
    intro w
    rw [piece_eval,axis_coeff,hl w v (by simp)]
    have he : monomial (Finsupp.single h b) c = C c * X h ^ b := by
      rw [X_pow_eq_monomial,C_mul_monomial,mul_one]
    rw [he,map_mul,eval_C,map_pow,eval_X]
  have hc : (piece h b P).support = {Finsupp.single h b} := by
    classical
    rw [he,support_monomial]
    exact ite_eq_right hv
  refine ⟨((piece_mem (P := P) (h := h) (b := b) _).mp ?_).1,?_⟩
  · rw [hc]; exact mem_singleton_self _
  · intro e he hb
    have hu := (piece_mem (P := P) (h := h) (b := b) _).mpr
      ⟨he,le_antisymm (H.2.2.1 _ he) hb⟩
    rwa [hc,mem_singleton] at hu

lemma isolate {z : Exp} (hP : Box (h+1) p n P)
    (hO : Opposite p (weights p P) (chart p h P) m)
    (hz : z ∈ P.support) (hc : ∀ e ∈ P.support, e h ≤ z h) :
    ∃ Q R : MP k, Box (h+1) p n Q ∧ Box (h+1) p m R ∧
      OnInverse p Q R ∧ Pure h (z h) Q := by
  obtain ⟨v,hv⟩ := axis_forces (h := h) hz
  rw [axis_coeff] at hv
  have ha : Admissible k p h (z h) n m P :=
    ⟨hP,opposite_box (fun _ hw => (hP _ hw).1) hO,hc,v,hv⟩
  obtain ⟨Q,hQ,hL⟩ := normalize ha
  obtain ⟨R,hR,he⟩ := hQ.2.1
  exact ⟨Q,R,hQ.1,hR,he,pure_of_constant hQ hL⟩

end ABCHeight.InverseWitt.TopTerm
end
