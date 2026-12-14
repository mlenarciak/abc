import InverseWittReversal

noncomputable section

section
/-! # Evaluation in the universal coordinates -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {p a b L : ℕ} [Fact p.Prime] {k : Type*} [Field k]

def point (p L : ℕ) (k : Type*) [Field k] : WittVector p (MP k) :=
  init L (WittVector.mk p MvPolynomial.X)

omit [Fact p.Prime] in
lemma point_small : Small L 1 (point p L k) := by
  intro j
  rw [point,coeff_init,coeff_mk,one_mul]
  split
  · exact Box.var p ‹j < L›
  · exact Box.zero _ _

lemma map_init {K F : Type*} [CommRing K] [CommRing F] (v : K →+* F)
    (b : ℕ) (Z : WittVector p K) :
    WittVector.map v (init b Z) = init b (WittVector.map v Z) := by
  ext1 j
  rw [map_coeff,coeff_init,coeff_init,map_coeff]
  split <;> simp

lemma read_point (T : WittVector p k) :
    WittVector.map (MvPolynomial.eval T.coeff) (point p L k) = init L T := by
  rw [point,map_init]
  congr 1
  ext1 j
  rw [map_coeff,coeff_mk,MvPolynomial.eval_X]

lemma truncate_init (Z : WittVector p k) (L : ℕ) :
    truncate L (init L Z) = truncate L Z := by
  apply TruncatedWittVector.ext
  intro i
  rw [coeff_truncate,coeff_truncate,coeff_init,ite_eq_left i.isLt]

lemma init_truncated {W Z : WittVector p k} (H : truncate L W = truncate L Z)
    (hb : b ≤ L) : init b W = init b Z := by
  ext1 j
  rw [coeff_init,coeff_init]
  split
  · exact congrArg (fun U : TruncatedWittVector p L k => U.coeff ⟨j,by omega⟩) H
  · rfl

lemma truncate_partial (a : ℕ) {W Z : WittVector p k} (H : truncate L W = truncate L Z) :
    truncate L (partialSum a W) = truncate L (partialSum a Z) := by
  simp only [partialSum,map_sum,map_mul,map_pow,map_neg,H]

lemma coeff_top {U V : WittVector p k} {h : ℕ} (H : truncate (h+1) U = truncate (h+1) V) :
    U.coeff h = V.coeff h :=
  congrArg (fun Z : TruncatedWittVector p (h+1) k => Z.coeff ⟨h,by omega⟩) H

lemma map_head {K F : Type*} [CommRing K] [CommRing F] (v : K →+* F)
    (b : ℕ) (Z : WittVector p K) :
    WittVector.map v (head b Z) = head b (WittVector.map v Z) := by
  rw [head,map_neg,map_init,map_neg,head]

lemma head_truncated {W Z : WittVector p k} (H : truncate L W = truncate L Z)
    (hb : b ≤ L) : head b W = head b Z := by
  rw [head,head,init_truncated (W := -W) (Z := -Z) (by rw [map_neg,map_neg,H] : truncate L (-W) = truncate L (-Z)) hb]

lemma read_left (a b : ℕ) (Z : WittVector p k) :
    MvPolynomial.eval Z.coeff ((left b (point p (a+b+1) k)).coeff (a+b)) =
      (left b Z).coeff (a+b) := by
  rw [← map_coeff,left,map_add,map_mul,map_mul,map_natCast,read_point,map_head,
    show WittVector.map (MvPolynomial.eval Z.coeff) (partialSum b (point p (a+b+1) k)) =
      partialSum b (init (a+b+1) Z) by
        simp only [partialSum,map_sum,map_mul,map_pow,map_neg,map_natCast,read_point]]
  apply coeff_top
  rw [left,map_add,map_mul,map_mul,truncate_init,
    head_truncated (truncate_partial b (truncate_init Z (a+b+1))) (by omega : b ≤ a+b+1),
    map_add,map_mul,map_mul]

lemma read_right_at (a b h : ℕ) (hb : b ≤ h+1) (Z : WittVector p k) :
    MvPolynomial.eval Z.coeff ((right a b (point p (h+1) k)).coeff (h)) =
      (right a b Z).coeff (h) := by
  rw [← map_coeff,right,map_sub,map_neg,map_mul,map_mul,map_natCast,map_sub,map_head,
    read_point,show WittVector.map (MvPolynomial.eval Z.coeff) (partialSum a (point p (h+1) k)) =
      partialSum a (init (h+1) Z) by
        simp only [partialSum,map_sum,map_mul,map_pow,map_neg,map_natCast,read_point]]
  apply coeff_top
  rw [right,map_sub,map_neg,map_mul,map_mul,map_sub,
    head_truncated (truncate_init Z (h+1)) hb,
    truncate_partial a (truncate_init Z (h+1)),truncate_init,map_sub,map_neg,map_mul,map_mul,map_sub]

lemma read_right (a b : ℕ) (Z : WittVector p k) :
    MvPolynomial.eval Z.coeff ((right a b (point p (a+b+1) k)).coeff (a+b)) =
      (right a b Z).coeff (a+b) := read_right_at a b _ (by omega) Z

end ABCHeight.InverseWitt.Mesh
end

section
/-! # A mixed power split without any division by binomial coefficients -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b L i j d : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

def Separate (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (L d i j : ℕ) : Prop :=
  ∃ U V : WittVector p (MP k), Small L i U ∧ Small L j V ∧
    ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
      truncate L (readAt U Z.coeff - readAt V T.coeff) =
        truncate L (Z^i*(-T)^j * (p : WittVector p k)^d)

lemma left_zero (d j : ℕ) : Separate k p L d 0 j := by
  let T := point p L k
  have ht : Small L 1 T := point_small
  have hx : Small L j (-( (-T)^j * (p : WittVector p (MP k))^d)) := by
    simpa only [one_mul,zero_mul,add_zero] using
      ((ht.neg.pow j).mul ((Small.nat p).pow d)).neg
  refine ⟨0,_,?_,hx,?_⟩
  · simpa using (Small.nat (L := L) (p := p) (k := k) 0)
  intro U V he
  simp only [readAt,T,map_zero,map_neg,map_mul,map_pow,map_natCast,read_point,
    pow_zero,one_mul,zero_sub,neg_neg,truncate_init]

lemma right_zero (d i : ℕ) : Separate k p L d i 0 := by
  let Z := point p L k
  have hz : Small L 1 Z := point_small
  have hx : Small L i (Z^i * (p : WittVector p (MP k))^d) := by
    simpa only [one_mul,zero_mul,add_zero] using
      (hz.pow i).mul ((Small.nat p).pow d)
  refine ⟨_,0,hx,?_,?_⟩
  · simpa using (Small.nat (L := L) (p := p) (k := k) 0)
  intro U V he
  simp only [readAt,Z,map_zero,map_mul,map_pow,map_natCast,read_point,
    pow_zero,mul_one,sub_zero,truncate_init]

omit [CharP k p] [Infinite k] in
lemma mixed_step (Z T : WittVector p k) (he : Z+T+p*Z*T=0) (i j d : ℕ) :
    Z^(i+1)*(-T)^j*p^d - Z^i*(-T)^(j+1)*p^d =
      Z^(i+1)*(-T)^(j+1)*p^(d+1) := by
  rw [pow_succ Z,pow_succ (-T),pow_succ (p : WittVector p k)]
  linear_combination (Z^i*(-T)^j*p^d)*he

lemma separate (hd : i+j ≤ d+1) : Separate k p L d i j := by
  induction d generalizing i j with
  | zero =>
    rcases (show i = 0 ∨ j = 0 by omega) with rfl|rfl
    · exact left_zero _ _
    · exact right_zero _ _
  | succ d ih =>
    cases i with
    | zero => exact left_zero _ _
    | succ i =>
      cases j with
      | zero => exact right_zero _ _
      | succ j =>
        obtain ⟨A,B,hA,hB,hAB⟩ := ih (i := i+1) (j := j) (by omega)
        obtain ⟨C,D,hC,hD,hCD⟩ := ih (i := i) (j := j+1) (by omega)
        refine ⟨_,_,hA.sub (hC.mono (Nat.le_succ i)),(hB.mono (Nat.le_succ j)).sub hD,?_⟩
        intro Z T he
        have hs (W X : WittVector p (MP k)) (v : ℕ → k) :
            readAt (W-X) v = readAt W v - readAt X v := map_sub _ _ _
        rw [hs,hs,sub_sub_sub_comm,← mixed_step Z T he i j d,map_sub,hAB Z T he,hCD Z T he,
          map_sub]

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Visibility of the split coordinate on its highest axis -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b h : ℕ} [Fact p.Prime] {Q : MP k}

def axis (h : ℕ) (x : k) : ℕ → k := fun i => if i=h then x else 0

def Visible (h : ℕ) (P : MP k) (b : ℕ) (v : k) : Prop :=
  ∀ x : k, MvPolynomial.eval (axis h x) P = v*x^b

lemma split_visible (a b : ℕ) :
    Visible (a+b) ((left b (point p (a+b+1) k)).coeff (a+b)) 1 1 := by
  intro t
  let Z := WittVector.mk p (axis (a+b) t)
  have hz : truncate b Z = 0 := by
    apply TruncatedWittVector.ext
    intro i
    rw [coeff_truncate,TruncatedWittVector.coeff_zero]
    exact ite_eq_right (by have := i.isLt; omega : i.val ≠ a+b)
  have h0 : truncate b (partialSum b Z) = truncate b (0 : WittVector p k) := by
    simp [partialSum,map_sum,map_mul,map_pow,map_neg,hz]
  have hu : head b (partialSum b Z) = 0 := by
    rw [head_truncated h0 le_rfl,head,neg_zero,neg_eq_zero]
    ext1 j
    rw [coeff_init,zero_coeff,ite_self]
  change MvPolynomial.eval Z.coeff _ = _
  rw [read_left,left,hu,mul_zero,add_zero,one_mul,pow_one]
  exact ite_eq_left rfl

def testLine (h : ℕ) (k : Type*) [Field k] : MP k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun t => if t=h then Polynomial.X else 0)

omit [Fact p.Prime] in
lemma visible_testLine [Infinite k] {v : k} (H : Visible h Q b v) :
    testLine h k Q = Polynomial.C v * Polynomial.X^b := by
  apply Polynomial.funext
  intro t
  have hh : (Polynomial.evalRingHom t).comp (testLine h k) = MvPolynomial.eval (axis h t) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [testLine]
    · intro i
      rw [RingHom.comp_apply,testLine,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X,axis]
      split
      · exact Polynomial.eval_X
      · exact map_zero _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    ← Polynomial.coe_evalRingHom,← RingHom.comp_apply,hh,H]

omit [Fact p.Prime] in
lemma testLine_detects {Q : MP k} {b : ℕ} (hc : (testLine h k Q).coeff b ≠ 0) :
    Finsupp.single h b ∈ Q.support := by
  by_contra ht
  apply hc
  rw [MvPolynomial.as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun e he => ?_
  rw [testLine,MvPolynomial.eval₂Hom_monomial]
  by_cases hu : ∃ t ∈ e.support, t ≠ h
  · obtain ⟨t,ht',hneq⟩ := hu
    rw [Finsupp.prod,Finset.prod_eq_zero ht',mul_zero,Polynomial.coeff_zero]
    rw [ite_eq_right hneq,zero_pow (Finsupp.mem_support_iff.mp ht')]
  push Not at hu
  have he' : e = Finsupp.single h (e h) := by
    ext1 t
    by_cases h2 : t=h
    · rw [h2,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h2,Finsupp.notMem_support_iff.mp (fun hh => h2 (hu _ hh))]
  have hh : b ≠ e h := by
    intro hb
    exact ht (hb.symm ▸ (he' ▸ he : Finsupp.single h (e h) ∈ Q.support))
  rw [he']
  rw [Finsupp.prod_single_index (by simp),ite_eq_left rfl,
    Polynomial.coeff_C_mul_X_pow,ite_eq_right hh]

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Products of split Witt coordinates -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b c h u v w y : ℕ} [Fact p.Prime]

def Block (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h b u v : ℕ) : Prop :=
  ∃ Q R : MP k, Box (h+1) p (u*p^h) Q ∧ Box (h+1) p (v*p^h) R ∧
    Presents p Q R ∧ Visible h Q b 1

lemma Block.mul (H : Block k p h b u v) (G : Block k p h c w y) :
    Block k p h (b+c) (u+w) (v+y) := by
  obtain ⟨Q,R,hQ,hR,he,ht⟩ := H
  obtain ⟨S,T,hS,hT,he',ht'⟩ := G
  refine ⟨Q*S,R*T,?_,?_,?_,?_⟩
  · rw [add_mul]
    exact hQ.mul hS
  · rw [add_mul]
    exact hR.mul hT
  · intro U V hu hv hp
    rw [map_mul,map_mul,he U V hu hv hp,he' U V hu hv hp]
  · intro t
    rw [map_mul,ht,ht',pow_add,one_mul,one_mul,one_mul]

lemma Block.one : Block k p h 0 0 0 := by
  refine ⟨1,1,?_,?_,?_,?_⟩
  · rw [zero_mul]; exact Box.one _
  · rw [zero_mul]; exact Box.one _
  · intro U V hu hv hp
    rw [map_one,map_one]
  · intro t
    rw [map_one,pow_zero,one_mul]

variable [CharP k p] [Infinite k]

lemma Block.single (a b : ℕ) : Block k p (a+b) 1 (b+1) (a+1) := by
  refine ⟨_,_,(point_small (p := p) (L := a+b+1) (k := k)).left b (a+b),
    (point_small (p := p) (L := a+b+1) (k := k)).right a b (a+b),?_,split_visible a b⟩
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
  change MvPolynomial.eval Z.coeff _ = MvPolynomial.eval T.coeff _
  rw [read_left,read_right,split_coeff Z T hz]

lemma build (H : u+v = h*b) : Block k p h b (b+u) (b+v) := by
  induction b generalizing u v with
  | zero =>
    rw [mul_zero] at H
    rw [show u = 0 by omega,show v = 0 by omega]
    exact Block.one
  | succ b ih =>
    rw [Nat.mul_succ] at H
    let j := min h u
    let i := h-j
    have hi : i+j=h := by unfold i j; omega
    have hu : j ≤ u := by unfold j; omega
    have hv : i ≤ v := by unfold i j; omega
    have B : Block k p h 1 (j+1) (i+1) := hi ▸ Block.single i j
    have W := ih (u := u-j) (v := v-i) (by omega)
    rw [show b.succ+u = b+(u-j)+(j+1) by omega,
      show b.succ+v = b+(v-i)+(i+1) by omega]
    exact W.mul B

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Exact attainability on the full grid of p^h multiples -/

namespace ABCHeight.InverseWitt

open Finset MvPolynomial Mesh
variable {k : Type*} [Field k] {p b h u v n m r : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

def RegionPoint (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    (h b r n m : ℕ) : Prop :=
  ∃ (Q R : MP k) (z : Exp),
    (∀ y ∈ Q.support, Fits (h+1) y ∧ wt p y ≤ n) ∧ (∀ y ∈ R.support, wt p y ≤ m) ∧
    OnInverse p Q R ∧ z ∈ Q.support ∧ z h = b ∧ z 0%p = r

def FullGrid (p h b r n m : ℕ) : Prop :=
  b ≤ (n-r)/p^h ∧ b ≤ (m-r)/p^h ∧ (h+2)*b ≤ (n-r)/p^h+(m-r)/p^h

theorem grid_construct (hb : 0 < b) (H : FullGrid p h b r n m) :
    ∃ (Q R : MP k) (z : Exp),
      (∀ y ∈ Q.support, Fits (h+1) y ∧ wt p y ≤ n) ∧
      (∀ y ∈ R.support, Fits (h+1) y ∧ wt p y ≤ m) ∧ Presents p Q R ∧
      z ∈ Q.support ∧ z = Finsupp.single 0 r + Finsupp.single h b := by
  obtain ⟨hl,hr,ht⟩ := H
  rw [add_mul] at ht
  let u := min (h*b) ((n-r)/p^h-b)
  let v := h*b-u
  have he : u+v = h*b := by unfold v u; omega
  have hu : b+u ≤ (n-r)/p^h := by unfold u; omega
  have hv : b+v ≤ (m-r)/p^h := by unfold v u; omega
  obtain ⟨Q,R,hQ,hR,hpair,hvis⟩ := Mesh.build (k := k) (p := p) he
  have hmem : Finsupp.single h b ∈ Q.support := by
    apply testLine_detects
    rw [visible_testLine hvis,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    exact one_ne_zero
  have hz := Mesh.Box.var (k := k) p (Nat.succ_pos h)
  rw [pow_zero] at hz
  have hn := (hz.pow r).mul hQ
  rw [one_mul] at hn
  have hr' : Mesh.Box (h+1) p r (inverseTerm p 0 r : MP k) := by
    intro e hh
    refine ⟨?_,?_⟩
    · intro i hi
      have := inverseTerm_fits 0 r hh i hi
      omega
    · simpa only [zero_add,pow_zero,one_mul] using inverseTerm_weight 0 r _ hh
  have hm := hr'.mul hR
  have hle {t w : ℕ} (htw : b+t ≤ (w-r)/p^h) :
      r+(b+t)*p^h ≤ w := by
    have hp : 0 < p^h := pow_pos (Fact.out : p.Prime).pos _
    have := (Nat.le_div_iff_mul_le hp).mp htw
    have hpos : 0 < (b+t)*p^h := Nat.mul_pos (by omega) hp
    omega
  refine ⟨_,_,_,hn.mono (hle hu),hm.mono (hle hv),?_,?_,rfl⟩
  · intro U V hU hV hUV
    rw [map_mul,map_mul,inverseTerm_presents 0 r U V hU hV hUV,hpair U V hU hV hUV]
  · rw [mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp hmem

theorem grid_possible (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (H : FullGrid p h b r n m) : RegionPoint k p h b r n m := by
  obtain ⟨Q,R,z,hQ,hR,he,hz,hz'⟩ := grid_construct (k := k) hb H
  refine ⟨Q,R,z,hQ,fun _ h => (hR _ h).2,he.onInverse,hz,?_,?_⟩
  · rw [hz',Finsupp.add_apply,Finsupp.single_eq_of_ne hh.ne',Finsupp.single_eq_same,zero_add]
  · rw [hz',Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hh.ne,
      add_zero,Nat.mod_eq_of_lt hr]

end ABCHeight.InverseWitt
end
