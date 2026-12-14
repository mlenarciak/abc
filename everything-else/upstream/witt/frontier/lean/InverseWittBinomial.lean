import InverseWittScalar

noncomputable section

section
/-!
# Rounded degree budgets in the normalized chart
-/

namespace ABCHeight.InverseWitt

open Finset Polynomial WittVector

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m r : ℕ} {Q P R : MP k} {z : Exp}

lemma round_allowance {p r i m : ℕ} (hi : i % p = 0) (hh : r+i ≤ m) :
    i ≤ p*((m-r)/p) := by
  obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  by_cases hp : p = 0
  · simp [hp]
  apply Nat.mul_le_mul_left
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp)).mpr
  rw [mul_comm]
  omega

lemma Stripped.other (H : Stripped p r Q P)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e) (hm : Opposite p (weights p Q) (chart p h Q) m) :
    Opposite p (weights p P) (chart p h P) (p*((m-r)/p)) := by
  intro W
  let A (i : ℕ) := X^i * expand k p (shiftPolynomial W (chart p h P i))
  have hA (i : ℕ) (x : k) : (A i).eval x =
      x^i * MvPolynomial.eval (W + teichmuller p (x^p)).coeff (chart p h P i) := by
    unfold A
    rw [eval_mul,eval_pow,eval_X,expand_eq_comp_X_pow,Polynomial.eval_comp,
      eval_pow,eval_X,shiftPolynomial_eval]
  obtain ⟨U,hU,hval⟩ := hm.residue r W
  have he : U = X^r * ∑ i ∈ weights p P, A i := by
    apply Polynomial.funext
    intro x
    rw [hval,H.weights_eq,sum_image (fun _ _ _ _ he => Nat.add_left_cancel he),eval_mul,
      eval_pow,eval_X,eval_finsetSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [H.chart_eq hQ hi,hA,pow_add,mul_assoc]
  refine ⟨∑ i ∈ weights p P, A i, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hz : j%p = 0
    · have hlt : m < j+r := by
        by_contra! hle
        exact hj.not_ge (round_allowance hz (by rwa [add_comm]))
      have hh := coeff_eq_zero_of_natDegree_lt (hU.trans_lt hlt)
      rwa [he,coeff_X_pow_mul] at hh
    · rw [finsetSum_coeff]
      apply sum_eq_zero
      intro i hi
      exact shiftPolynomial_gap W _ i j (fun he' => hz (he'.symm.trans (H.mod_zero hi)))
  · intro x
    simp only [eval_finsetSum,hA]

end ABCHeight.InverseWitt
end

section
/-!
# A polynomial with independent arc coordinates

Introduce independent scalar entries for the terms p^j [t^(h-j)].
Each uses just coordinate j in characteristic p. Witt addition of these
entries and an arbitrary translated vector is polynomial. Teichmüller
dilation then realizes the original plane.
-/

namespace ABCHeight.InverseWitt

open Finset WittVector

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

def stair (p h j : ℕ) := (h-j)*p^j

def stairWt (p h : ℕ) (e : Exp) := e.sum fun j l => stair p h j * l

def singleSlot (p : ℕ) (j : ℕ) {A : Type*} (x : A) [Zero A] : WittVector p A :=
  WittVector.mk p fun l => if l = j then x else 0

def flagSlots (p h : ℕ) [Fact p.Prime] (k : Type*) [Field k] :
    WittVector p (MP k) :=
  ∑ j ∈ range (h+1), singleSlot p j (MvPolynomial.X j)

def translated (h : ℕ) (P : MP k) (R : WittVector p k) : MP k :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (flagSlots p h k + WittVector.map MvPolynomial.C R).coeff P

def slotValues (p h : ℕ) (t u : k) : ℕ → k := fun j =>
  t ^ stair p h j * (u⁻¹)^(p^j)

theorem slots_scaled (t u : k) (hu : u ≠ 0) (h : ℕ) :
    teichmuller p u * WittVector.map (MvPolynomial.eval (slotValues p h t u))
      (flagSlots p h k) =
        ∑ j ∈ range (h+1), (p : WittVector p k)^j * teichmuller p (t^(h-j)) := by
  rw [flagSlots,map_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm ((p : WittVector p k)^j)]
  ext1 l
  rw [scale_coeff,scale_coeff,WittVector.map_coeff]
  change u^(p^l) * MvPolynomial.eval _
    (if l = j then MvPolynomial.X j else 0) = _
  split
  · subst l
    rw [MvPolynomial.eval_X,coeff_p_pow,mul_one]
    rw [slotValues,stair,pow_mul,mul_left_comm,← mul_pow,mul_inv_cancel₀ hu,one_pow,mul_one]
  · next hj => rw [map_zero,coeff_p_pow_eq_zero _ _ hj,mul_zero,mul_zero]

omit [CharP k p] in
theorem translated_eval (h : ℕ) (P : MP k) (R : WittVector p k) (v : ℕ → k) :
    MvPolynomial.eval v (translated h P R) =
      MvPolynomial.eval (WittVector.map (MvPolynomial.eval v) (flagSlots p h k) + R).coeff P := by
  have hc : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id k := RingHom.ext fun t => MvPolynomial.eval_C t
  have hw : WittVector.map (MvPolynomial.eval v) (WittVector.map MvPolynomial.C R) = R := by
    ext1 j
    exact MvPolynomial.eval_C _
  rw [translated,MvPolynomial.map_eval₂Hom,hc]
  simp_rw [← WittVector.map_coeff,map_add,hw]
  rfl

theorem plane_scaled (h : ℕ) (P : MP k) (R : WittVector p k) (i : ℕ)
    (t u : k) (hu : u ≠ 0) :
    ((plane h (layer p P i) R).map (Polynomial.evalRingHom t)).eval u =
      u^i * MvPolynomial.eval (slotValues p h t u) (translated h (layer p P i) R) := by
  rw [plane_eval,translated_eval,← layer_scale,mul_add,slots_scaled t u hu]
  rfl

theorem slot_monomial (p h : ℕ) (t u : k) (e : Exp) :
    (∏ j ∈ e.support, slotValues p h t u j ^ e j) =
      t^(stairWt p h e) * (u⁻¹)^(wt p e) := by
  simp_rw [slotValues,mul_pow,← pow_mul]
  rw [Finset.prod_mul_distrib,stairWt,wt,Finsupp.sum,Finsupp.sum,
    Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]

theorem plane_torus (h : ℕ) (P : MP k) (R : WittVector p k) (i : ℕ)
    (t u : k) (hu : u ≠ 0) :
    let G := translated h (layer p P i) R
    ((plane h (layer p P i) R).map (Polynomial.evalRingHom t)).eval u =
      ∑ e ∈ G.support, u^i * (G.coeff e * (t^(stairWt p h e) * (u⁻¹)^(wt p e))) := by
  dsimp only
  rw [plane_scaled _ _ _ _ _ _ hu,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [slot_monomial]

end ABCHeight.InverseWitt
end

section
/-!
# Support of the two-variable plane

Removing negative powers by a common multiple of the independent
variable gives a polynomial identity. It suffices that the field is infinite.
-/

namespace ABCHeight.InverseWitt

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

end ABCHeight.InverseWitt
end

section
/-! # Isolating a selected index on the leading face -/

namespace ABCHeight.InverseWitt

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i : ℕ} {Q : MP k} {z d : Exp}

omit [Fact p.Prime] [CharP k p] in
lemma Leading.singleton {I : Finset ℕ} {f : ℕ → MP k}
    (hl : Leading p N I f i d) {u : EndTerm} (hu : u ∈ endFace p N I f i d) :
    Leading p N {u.1} f u.1 u.2 := by
  obtain ⟨⟨ha,hI⟩,ht⟩ := endFace_mem.mp hu
  refine ⟨⟨mem_singleton_self _,ha.2⟩,?_⟩
  intro r e he
  have hr := mem_singleton.mp he.1
  subst r
  have hs := hl.2 _ e ⟨ha.1,he.2⟩
  refine ⟨hs.1.trans_eq hI.symm,fun heq => ?_⟩
  have hs' := hs.2 (heq.trans hI)
  refine ⟨hs'.1.trans_eq ht.symm,fun hte => ⟨?_,le_rfl⟩⟩
  intro j hj
  exact ((hs'.2 (hte.trans ht)).1 j hj).trans
    ((((hl.2 _ _ ha).2 hI).2 ht).1 j hj).symm

end ABCHeight.InverseWitt
end

section
/-! # Normalizing the endpoint polynomial on a face -/

namespace ABCHeight.InverseWitt

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {a b l H D s : ℕ}

lemma unit_degree (a : ℕ) :
    ((1+X^p)^a : Polynomial k).natDegree = p*a := by
  simpa only [pow_zero,one_mul,zero_add] using endFactor_degree (p := p) k 0 a

lemma unit_nonzero (a : ℕ) :
    ((1+X^p)^a : Polynomial k) ≠ 0 := by
  apply pow_ne_zero
  have hp := (Fact.out : p.Prime).pos
  intro he
  have hc := unit_degree (k := k) (p := p) 1
  rw [he,pow_one,natDegree_zero,mul_one] at hc
  omega

def facePiece (p a s : ℕ) (c : k) : Polynomial k :=
  X^(p*s) * (C c * (1+X^p)^(a-s))

variable {N i : ℕ} {d : Exp} {I : Finset ℕ} {f : ℕ → MP k}

def deltaFace (d : Exp) (u : EndTerm) := d 0 - u.2 0

lemma Leading.face_index (hl : Leading p N I f i d) {u : EndTerm}
    (hu : u ∈ endFace p N I f i d) :
    u.1 = i+p*deltaFace d u ∧ u.2 0 = d 0-deltaFace d u := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨hle,_,he⟩ := hl.endFace_data hu
  rw [Index,end_wt_split,mul_add,← add_assoc] at he
  have he' := Nat.add_right_cancel he
  have hle' : u.2 0 ≤ d 0 := Nat.le_of_mul_le_mul_left (by omega : p*(u.2 0) ≤ p*(d 0)) hp
  unfold deltaFace
  rw [Nat.mul_sub]
  omega

end ABCHeight.InverseWitt
end

section
/-! # Writing a boundary polynomial in one variable -/

namespace ABCHeight.InverseWitt

open Finset Polynomial
variable {k : Type*} [Field k] {p a b l D B s : ℕ}

def faceCore (a s : ℕ) (c : k) := X^s * (C c * (1+X)^(a-s))

lemma faceCore_expand (p a s : ℕ) (c : k) :
    expand k p (faceCore a s c) = facePiece p a s c := by
  rw [faceCore,facePiece,map_mul,map_mul,map_pow,map_pow,expand_X,expand_C,
    map_add,map_one,expand_X,← pow_mul]


end ABCHeight.InverseWitt
end

section
/-! # Any surviving binomial coefficient controls the gap on a face -/

namespace ABCHeight.InverseWitt

open Finset Polynomial
variable {k : Type*} [Field k] {p a b D j : ℕ} [Fact p.Prime] [CharP k p]
    {N i : ℕ} {d : Exp} {I : Finset ℕ} {f : ℕ → MP k}

lemma Leading.coeff_gap (hl : Leading p N I f i d)
    (hdeg : (endPoly p N I f i d).natDegree ≤ i+p*b)
    (hD : d 0+D = a+b)
    (hs : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ a)
    (hj : ¬ p ∣ a.choose j)
    (hg : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ j → deltaFace d u = 0) :
    j ≤ D := by
  let S := endFace p N I f i d
  let W (b : ℕ) (u : EndTerm) := faceCore b (deltaFace d u) ((f u.1).coeff u.2)
  let Q := ∑ u ∈ S, W a u
  have he : endPoly p N I f i d * (1+X^p)^a =
      X^i * (1+X^p)^(d 0) * expand k p Q := by
    unfold Q W S
    rw [endPoly,map_sum,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro u hu
    obtain ⟨he,hz⟩ := hl.face_index hu
    have ht : deltaFace d u ≤ d 0 := Nat.sub_le ..
    have hr : d 0-deltaFace d u+a = d 0+(a-deltaFace d u) := by
      have := hs u hu
      omega
    rw [he,hz,pow_add,faceCore_expand,facePiece]
    calc
      _ = X^i*X^(p*deltaFace d u)*C ((f (i+p*deltaFace d u)).coeff u.2)*
          (1+X^p)^(d 0-deltaFace d u+a) := by rw [pow_add]; ring
      _ = _ := by rw [hr,pow_add]; ring
  have hn := mul_ne_zero hl.endPoly_ne (unit_nonzero (p := p) a)
  rw [he] at hn
  have hQ := (mul_ne_zero_iff.mp hn).2
  have ht := congrArg natDegree he
  rw [natDegree_mul hl.endPoly_ne (unit_nonzero _),unit_degree,
    natDegree_mul (mul_ne_zero_iff.mp hn).1 hQ,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (unit_nonzero _),natDegree_X_pow,unit_degree,
    natDegree_expand,mul_comm Q.natDegree p] at ht
  have hle : Q.natDegree ≤ D := by
    have hv := congrArg (p * ·) hD
    rw [mul_add,mul_add] at hv
    exact Nat.le_of_mul_le_mul_left (by omega : p*Q.natDegree ≤ p*D)
      (Fact.out : p.Prime).pos
  apply le_trans _ hle
  apply le_natDegree_of_ne_zero
  have hi : (⟨i,d⟩ : EndTerm) ∈ S := endFace_mem.mpr ⟨⟨hl.1,rfl⟩,rfl⟩
  unfold Q
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem _ hi]
  · change (faceCore a (d 0 - d 0) ((f i).coeff d)).coeff j ≠ 0
    rw [faceCore,Nat.sub_self,Nat.sub_zero,pow_zero,one_mul,coeff_C_mul,
      coeff_one_add_X_pow]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hl.1.2)
      (fun h => hj ((CharP.cast_eq_zero_iff k p _).mp h))
  · intro u hu hne
    have hlt : j < deltaFace d u := by
      by_contra! h
      apply hne
      apply hl.endFace_unique hu
      rw [(hl.face_index hu).1,hg u hu h,mul_zero,add_zero]
    unfold W
    rw [faceCore,coeff_X_pow_mul',ite_eq_right hlt.not_ge]

end ABCHeight.InverseWitt
end

section
/-!
# A sharper estimate by separating the coordinates below a cut

The mass below level j accounts for the complete low residue. If one
unit of mass from level h is missing, every position below j costs an
additional h-j units in the staircase.
-/

namespace ABCHeight.InverseWitt

open Finset

def belowWt (p j : ℕ) (d : Exp) :=
  ∑ t ∈ d.support, if t < j then p^t * d t else 0

lemma belowWt_split (p j : ℕ) (d : Exp) :
    ∃ c : ℕ, wt p d = belowWt p j d + p^j*c := by
  refine ⟨∑ t ∈ d.support, if j ≤ t then p^(t-j)*d t else 0, ?_⟩
  rw [belowWt,mul_sum,← Finset.sum_add_distrib,wt,Finsupp.sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t < j
  · simp [ht,Nat.not_le.mpr ht]
  · simp only [ite_eq_right ht,ite_eq_left (le_of_not_gt ht),zero_add]
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (le_of_not_gt ht)]

end ABCHeight.InverseWitt
end

section
/-!
# The maximum opposite weight under an ordinary allowance

Each unit of ordinary weight supported in coordinate t contributes to
each of the t+1 nested levels. Counting the available units above a cut
gives the exact integral capacity left in the lower h coordinates.
-/

namespace ABCHeight.InverseWitt

open Finset

def lowerCapacity (p h r : ℕ) : ℕ := ∑ t ∈ range h, p^t * (r / p^t)

lemma lowerCapacity_mono {a b : ℕ} (p h : ℕ) (hab : a ≤ b) :
    lowerCapacity p h a ≤ lowerCapacity p h b :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right hab)

lemma stair_sum (p h : ℕ) (e : Exp) :
    stairWt p h e = belowWt p h e + ∑ t ∈ range h, belowWt p t e := by
  induction h with
  | zero => simp [stairWt,stair,belowWt]
  | succ h ih =>
    rw [sum_range_succ,← add_assoc,add_right_comm,add_assoc,← ih]
    unfold stairWt belowWt
    rw [Finsupp.sum,Finsupp.sum,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold stair
    split
    · next ht =>
      rw [show h+1-t=1+(h-t) by omega,add_mul,one_mul,add_mul]
    · next ht =>
      rw [Nat.sub_eq_zero_of_le (by omega : h+1 ≤ t),
        Nat.sub_eq_zero_of_le (by omega : h ≤ t),zero_add]

lemma lowerCapacity_stair {p h r k : ℕ} {e : Exp}
    (hw : wt p e = p^h*k+r) :
    belowWt p h e+h*r ≤ stairWt p h e + lowerCapacity p h r := by
  rw [stair_sum,lowerCapacity,add_assoc,← sum_add_distrib]
  apply Nat.add_le_add_left
  conv_lhs => rw [← card_range h,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht => ?_
  have hle : t ≤ h := (mem_range.mp ht).le
  obtain ⟨c,hc⟩ := belowWt_split p t e
  have he := congrArg (· % p^t) (hw.symm.trans hc)
  rw [show p^h*k=p^t*(p^(h-t)*k) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hle],
    Nat.mul_add_mod,Nat.add_mul_mod_self_left] at he
  exact (Nat.mod_add_div r (p^t)).symm.le.trans
    (Nat.add_le_add_right (he.le.trans (Nat.mod_le ..)) _)


end ABCHeight.InverseWitt
end
