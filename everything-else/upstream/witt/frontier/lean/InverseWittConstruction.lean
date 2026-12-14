import InverseWittBinomial

noncomputable section

section
/-! # Splitting the weighted capacity at one digit -/

namespace ABCHeight.InverseWitt

open Finset

lemma capacity_decomp (p h q : ℕ) :
    lowerCapacity p (h+1) q =
      lowerCapacity p h (q%p^h)+(h+1)*(p^h*(q/p^h)) := by
  let c := p^h*(q/p^h)
  have he (t : ℕ) (ht : t ∈ range h) :
      p^t * (q/p^t) = p^t * ((q%p^h)/p^t) + c := by
    have hu := Nat.mod_add_div q (p^t)
    have hv := Nat.mod_add_div (q%p^h) (p^t)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (mem_range.mp ht).le)] at hv
    have hw := Nat.mod_add_div q (p^h)
    unfold c
    omega
  rw [lowerCapacity,sum_range_succ,sum_congr rfl he,sum_add_distrib,sum_const,
    card_range,smul_eq_mul,Nat.succ_mul,add_assoc]
  rfl

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

end ABCHeight.InverseWitt
end

section
/-! # Capacity of an exact power -/

namespace ABCHeight.InverseWitt
open Finset
variable {p b h N M e r n m : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

lemma capacity_pow (he : e < h) :
    lowerCapacity p h (p^e) = (e+1)*p^e := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [lowerCapacity]
  calc
    _ = ∑ t ∈ range (e+1), p^t * (p^e/p^t) := by
      symm
      refine sum_subset (range_mono he) ?_
      intro t ht hn
      have hte : e < t := by simp only [mem_range] at hn; omega
      rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp hte),mul_zero]
    _ = ∑ _t ∈ range (e+1), p^e := by
      apply sum_congr rfl
      intro t ht
      exact Nat.mul_div_cancel' (pow_dvd_pow p (Nat.le_of_lt_succ (mem_range.mp ht)))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

end ABCHeight.InverseWitt
end

section
/-! # Exact adjacent positions of the split -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {p a b j : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

def seam (a b : ℕ) (T : WittVector p k) : WittVector p k :=
  -((-T)^a) * (T-head b T) * p^a

def low (a b : ℕ) (T : WittVector p k) : WittVector p k :=
  match a with
  | 0 => init b (-T)
  | i+1 => right i b T

omit [CharP k p] in
lemma previous (a b : ℕ) (T : WittVector p k) :
    right a b T - low a b T = seam a b T := by
  cases a with
  | zero =>
    simp only [right,low,seam,partialSum,range_zero,sum_empty,head,pow_zero]
    ring
  | succ a =>
    simp only [right,low,seam,partialSum,sum_range_succ,pow_succ (p : WittVector p k)]
    ring

lemma next (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (a b : ℕ) :
    left b Z - right a b T = seam a b T * Z * p := by
  rw [left,right,init_prefix Z T he b,seam]
  have hZ := prefix_remainder Z T he a
  linear_combination he - ((p : WittVector p k)*(T-head b T))*hZ

lemma mul_lead (W A : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = 0) :
    (W*A).coeff j = W.coeff j * A.coeff 0 ^ (p^j) := by
  induction j generalizing W A with
  | zero => rw [mul_coeff_zero,pow_zero,pow_one]
  | succ j ih =>
    have he := V_drop W (h 0 (Nat.succ_pos _))
    calc
      (W*A).coeff (j+1) = (verschiebung (drop W) * A).coeff (j+1) := by rw [he]
      _ = (drop W * WittVector.frobenius A).coeff j := by
        rw [← verschiebung_mul_frobenius,verschiebung_coeff_add_one]
      _ = _ := by
        rw [ih (drop W) (WittVector.frobenius A) (fun i hi => h (i+1) (Nat.succ_lt_succ hi)),coeff_frobenius_charP,
          drop_coeff,← pow_mul,pow_succ']

lemma sewn (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (a b : ℕ) :
    (left b Z).coeff (a+b+1) - (right a b T).coeff (a+b+1) =
      ((right a b T).coeff (a+b) - (low a b T).coeff (a+b))^p *
      Z.coeff 0^(p^(a+b+1)) := by
  have H : ∀ j < a+b, (seam a b T).coeff j = 0 := by
    rw [add_comm]
    exact low_vanish T _ a b
  have G : ∀ j < a+b+1, (left b Z-right a b T).coeff j = 0 := by
    rw [next Z T he a b]
    have hu : truncate (a+b) (seam a b T) = 0 := by
      apply TruncatedWittVector.ext
      intro i
      rw [coeff_truncate,TruncatedWittVector.coeff_zero]
      exact H _ i.isLt
    rintro (_|j) hj
    · exact mul_charP_coeff_zero _
    rw [mul_charP_coeff_succ]
    have ht : truncate (a+b) (seam a b T * Z) = 0 := by rw [map_mul,hu,zero_mul]
    have hr := congrArg (fun U : TruncatedWittVector p (a+b) k =>
      U.coeff ⟨j,Nat.lt_of_succ_lt_succ hj⟩) ht
    rw [coeff_truncate,TruncatedWittVector.coeff_zero] at hr
    rw [hr,zero_pow (Fact.out : p.Prime).ne_zero]
  have H' : ∀ j < a+b, (right a b T-low a b T).coeff j = 0 := by
    rw [previous]
    exact H
  rw [← sub_coeff_eq _ _ _ (low_eq_of_sub_zero _ _ _ G),
      ← sub_coeff_eq _ _ _ (low_eq_of_sub_zero _ _ _ H'),previous,next Z T he,
      mul_charP_coeff_succ,mul_lead _ _ _ H,mul_pow,← pow_mul,pow_succ]

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Splitting the zeroth-coordinate power at the desired resolution -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b L i j d h u : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Box.extend {L' : ℕ} {P : MP k} (H : Box L p u P) (hL : L ≤ L') :
    Box L' p u P := by
  intro e he
  refine ⟨?_,(H _ he).2⟩
  intro t ht
  exact lt_of_lt_of_le ((H _ he).1 t ht) hL

omit [Infinite k] in
lemma same_zero (Z T : WittVector p k) (he : Z+T+p*Z*T = 0) : (-T).coeff 0 = Z.coeff 0 := by
  have H := congrArg (constantCoeff : WittVector p k →+* k) he
  rw [map_add,map_add,map_mul,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,zero_mul,
    add_zero,map_zero] at H
  exact (map_neg (constantCoeff : WittVector p k →+* k) T).trans (eq_neg_of_add_eq_zero_left H).symm

def Scalar (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h u v : ℕ) : Prop :=
  ∃ A B : MP k, Box (h+1) p u A ∧ Box (h+1) p v B ∧
    ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
      MvPolynomial.eval Z.coeff A - MvPolynomial.eval T.coeff B = Z.coeff 0 ^ (p^h)

end ABCHeight.InverseWitt.Mesh
end

section
/-! # The low correction and the side conditions at the top axis -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p a b L i j d h u : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

lemma read_low (a b : ℕ) :
    ∃ C : MP k, Box (a+b+1) p (a*p^(a+b)) C ∧
      ∀ T : WittVector p k, MvPolynomial.eval T.coeff C = (low a b T).coeff (a+b) := by
  cases a with
  | zero =>
    refine ⟨0,Box.zero _ _,?_⟩
    intro T
    rw [zero_add,map_zero,low,coeff_init,ite_eq_right (lt_irrefl _)]
  | succ a =>
    have H := (point_small (p := p) (L := (a+1)+b+1) (k := k)).right a b ((a+1)+b)
    refine ⟨_,H,?_⟩
    intro T
    rw [read_right_at a b _ (by omega),low]

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Box.axis_next {Q : MP k} (H : Box (h+1) p u Q) (G : Visible h Q 1 1)
    (t : k) : MvPolynomial.eval (axis (h+1) t) Q = 0 := by
  have hh : cut (h+1) (axis (h+1) t) = cut (h+1) (axis h (0:k)) := by
    funext j
    simp only [cut,axis]
    split_ifs <;> first | rfl | omega
  rw [← H.at_cut,hh,H.at_cut,G,pow_one,mul_zero]

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Box.lift_power {Q : MP k} (H : Box (h+1) p (i*p^h) Q) :
    Box (h+2) p (i*p^(h+1)) (Q^p) := by
  simpa only [pow_succ,mul_assoc] using (H.pow p).extend (Nat.le_succ (h+1))

omit [Infinite k] in
lemma read_scalar (h : ℕ) :
    ∃ C : MP k, Box (h+1) p (p^h) C ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        MvPolynomial.eval T.coeff C = Z.coeff 0 ^ (p^h) := by
  have H := Mesh.Box.var (k := k) p (Nat.succ_pos h)
  rw [pow_zero] at H
  have hb : Box (h+1) p 1 (-MvPolynomial.X 0 : MP k) := by
    simpa only [zero_sub] using (Box.zero p _).sub H
  have hc := hb.pow (p^h)
  rw [one_mul] at hc
  refine ⟨_,hc,?_⟩
  intro Z T he
  rw [map_pow,map_neg,MvPolynomial.eval_X,← same_zero Z T he,
    show (-T).coeff 0 = -T.coeff 0 from map_neg (constantCoeff : WittVector p k →+* k) T]

lemma read_ahead (a b : ℕ) :
    ∃ Q : MP k, Box (a+b+2) p ((b+1)*p^(a+b+1)) Q ∧
        Visible (a+b+1) Q 1 1 ∧ ∀ Z : WittVector p k,
          MvPolynomial.eval Z.coeff Q = (left b Z).coeff (a+b+1) := by
  rw [show a+b+2=a+b+1+1 by omega,show a+b+1=a+1+b by omega]
  exact ⟨_,(point_small (p := p) (L := a+1+b+1) (k := k)).left b (a+1+b),
    split_visible (a+1) b, read_left (a+1) b⟩

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Inserting a scalar separation at any adjacent pair of grid points -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b c h u v w y : ℕ} [Fact p.Prime]

def Piece (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h b u v : ℕ) : Prop :=
  ∃ Q R : MP k, Box (h+1) p u Q ∧ Box (h+1) p v R ∧
    Presents p Q R ∧ Visible h Q b 1

lemma as_presents {P Q : MP k} (H : OnInverse p P Q) : Presents p P Q := by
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
  exact H Z T hz

variable [CharP k p] [Infinite k] {a : ℕ}

lemma Scalar.insert (hc : Scalar k p (a+b+1) u v) :
    Piece k p (a+b+1) 1 ((b+1)*p^(a+b+1)+u) ((a+1)*p^(a+b+1)+v) := by
  obtain ⟨A,B,hA,hB,hAB⟩ := hc
  obtain ⟨C,hC,hc⟩ := read_scalar (p := p) (k := k) (a+b+1)
  obtain ⟨U,hU,hu⟩ := read_low (p := p) (k := k) a b
  obtain ⟨Q,hQ,hvis,hq⟩ := read_ahead (p := p) (k := k) a b
  let P := point p (a+b+1) k
  let X := (left b P).coeff (a+b)
  let Y := (right a b P).coeff (a+b)
  have hX : Box (a+b+1) p ((b+1)*p^(a+b)) X := point_small.left b _
  have hY : Box (a+b+1) p ((a+1)*p^(a+b)) Y := point_small.right a b _
  let R := (right a b (point p (a+b+2) k)).coeff (a+b+1)
  have hR : Box (a+b+2) p ((a+1)*p^(a+b+1)) R := point_small.right a b _
  have hUC : Box (a+b+2) p ((a+1)*p^(a+b+1)) (U^p*C) := by
    rw [add_mul,one_mul]
    exact hU.lift_power.mul hC
  refine ⟨Q-X^p*A,R-Y^p*B-U^p*C,(hQ.mono (Nat.le_add_right _ _)).sub (hX.lift_power.mul hA),
    ((hR.mono (Nat.le_add_right _ _)).sub (hY.lift_power.mul hB)).sub
       (hUC.mono (Nat.le_add_right _ _)),as_presents ?_,?_⟩
  · intro Z T he
    have H := sewn Z T he a b
    rw [sub_pow_char] at H
    rw [map_sub,map_sub,map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,
      hq,hu,hc Z T he]
    unfold X Y R P
    rw [read_left,read_right,read_right_at a b _ (by omega),split_coeff Z T he a b]
    rw [← hAB Z T he] at H ⊢
    linear_combination H
  · intro t
    have hh : MvPolynomial.eval (axis (a+b+1) t) X = 0 := hX.axis_next (split_visible a b) t
    rw [map_sub,map_mul,map_pow,hh,zero_pow (Fact.out : p.Prime).ne_zero,
      zero_mul,sub_zero,hvis]

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Products of adjacent fine intervals -/

namespace ABCHeight.InverseWitt.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b c h u v w y : ℕ} [Fact p.Prime]

lemma Piece.mul (H : Piece k p h b u v) (G : Piece k p h c w y) :
    Piece k p h (b+c) (u+w) (v+y) := by
  obtain ⟨Q,R,hQ,hR,he,ht⟩ := H
  obtain ⟨S,T,hS,hT,he',ht'⟩ := G
  refine ⟨Q*S,R*T,?_,?_,?_,?_⟩
  · exact hQ.mul hS
  · exact hR.mul hT
  · intro U V hu hv hp
    rw [map_mul,map_mul,he U V hu hv hp,he' U V hu hv hp]
  · intro t
    rw [map_mul,ht,ht',pow_add,one_mul,one_mul,one_mul]

variable [CharP k p] [Infinite k]

variable {d q : ℕ}

end ABCHeight.InverseWitt.Mesh
end

section
/-! # Individual degree lower bounds -/

namespace ABCHeight.InverseWitt
variable {p b h N M e r n m d : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

lemma RegionPoint.ends (H : RegionPoint k p h b r n m) (hh : 0 < h) :
    r+p^h*b ≤ n ∧ r+p^h*b ≤ m := by
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb,hr⟩ := H
  have B := sharp_residue (fun _ h => (hQ _ h).1)
    (fun _ h => (hQ _ h).2) hm he hz hh
  dsimp only at B
  rw [hb,hr,← mul_assoc p,← pow_succ',Nat.sub_add_cancel hh] at B
  exact ⟨B.1,B.2.1⟩

end ABCHeight.InverseWitt
end

section
/-!
# Scalar separations with charges inherited from another term

A polynomial must be zero when its inherited charge exceeds its
allowance. This convention permits multiplication without dividing
into cases when a branch has already spent its budget.
-/

namespace ABCHeight.InverseWitt.Spine
open Finset MvPolynomial Mesh
open scoped Pointwise

variable {k : Type*} [Field k] {p H n m u v a b g : ℕ} {P Q : MP k}

def Charged (H p n u : ℕ) (Q : MP k) : Prop :=
  ∀ e ∈ Q.support, Fits H e ∧ u + wt p e ≤ n

lemma Charged.box (h : Charged H p n 0 P) : Box H p n P := by simpa [Charged,Box] using h

lemma Charged.zero (H p n u : ℕ) : Charged H p n u (0 : MP k) := by simp [Charged]

lemma from_box (h : Box H p a P) (hu : u+a ≤ n) : Charged H p n u P :=
  fun _ he => ⟨(h _ he).1,(Nat.add_le_add_left (h _ he).2 _).trans hu⟩

lemma Charged.add (h : Charged H p n u P) (g : Charged H p n u Q) :
    Charged H p n u (P+Q) := by
  intro e he
  exact (mem_union.mp (support_add he)).elim (h e) (g e)

lemma Charged.mul (h : Box H p a P) (g : Charged H p n (u+a) Q) :
    Charged H p n u (P*Q) := by
  intro e he
  obtain ⟨b,hu,c,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  obtain ⟨hb,hb'⟩ := h _ hu
  obtain ⟨hc,hc'⟩ := g _ hv
  refine ⟨?_,by rw [wt_add]; omega⟩
  intro i hi
  rw [Finsupp.support_add_eq_union,mem_union] at hi
  exact hi.elim (hb i) (hc i)

lemma Charged.sum {ι : Type*} {s : Finset ι} {f : ι → MP k}
    (h : ∀ i ∈ s, Charged H p n u (f i)) : Charged H p n u (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Charged.zero _ _ _ _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

variable [Fact p.Prime] [CharP k p]

def Span (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (H g n m u v : ℕ) : Prop :=
  ∃ A B : MP k, Charged H p n u A ∧ Charged H p m v B ∧
    ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
      MvPolynomial.eval Z.coeff A - MvPolynomial.eval T.coeff B = Z.coeff 0 ^ g

omit [CharP k p] in
lemma Span.left (hH : 0 < H) (hu : u+g ≤ n) : Span k p H g n m u v := by
  have hz := Mesh.Box.var (k := k) p hH
  rw [pow_zero] at hz
  have hw := hz.pow g
  rw [one_mul] at hw
  refine ⟨_,0,from_box hw hu,Charged.zero _ _ _ _,?_⟩
  intro Z T he
  rw [map_pow,eval_X,map_zero,sub_zero]

lemma Span.right (hH : 0 < H) (hv : v+g ≤ m) : Span k p H g n m u v := by
  have hz := Mesh.Box.var (k := k) p hH
  rw [pow_zero] at hz
  have hc : Box H p 1 (-X 0 : MP k) := by simpa using (Box.zero p _).sub hz
  have hw := hc.pow g
  rw [one_mul] at hw
  have hw' : Box H p g (-((-X 0)^g) : MP k) := by simpa using (Box.zero p _).sub hw
  refine ⟨0,_,Charged.zero _ _ _ _,from_box hw' hv,?_⟩
  intro Z T he
  rw [map_zero,map_neg,map_pow,map_neg,eval_X,zero_sub,neg_neg,← same_zero Z T he,
    show (-T).coeff 0 = -T.coeff 0 from map_neg (WittVector.constantCoeff : WittVector p k →+* k) T]

end ABCHeight.InverseWitt.Spine
end

section
/-! # Splitting scalar powers into terms with simultaneous degree bounds -/

namespace ABCHeight.InverseWitt.Spine

open Mesh Finset WittVector MvPolynomial
variable {k : Type*} [Field k] {p d i j H s n m u v a b g : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

omit [CharP k p] [Infinite k] in
lemma Span.shift {L : ℕ} (h : Span k p L g a b 0 0)
    (hH : L ≤ H) (hu : u+a ≤ n) (hv : v+b ≤ m) : Span k p H g n m u v := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  exact ⟨A,B,from_box (hA.box.extend hH) hu,from_box (hB.box.extend hH) hv,he⟩

lemma basic (hij : i+j ≤ d+1) :
    Span k p (d+1) ((i+j)*p^d) (i*p^d) (j*p^d) 0 0 := by
  obtain ⟨U,V,hU,hV,hUV⟩ := separate (k := k) (p := p) (L := d+1) (d := d) hij
  refine ⟨_,_,from_box (hU d) (by omega),from_box (hV d) (by omega),?_⟩
  intro Z T he
  let A := readAt U Z.coeff
  let B := readAt V T.coeff
  have H (s : ℕ) (hs : s ≤ d) :
      (A-B).coeff s = (Z^i*(-T)^j * (p : WittVector p k)^d).coeff s :=
    congrArg (fun W : TruncatedWittVector p (d+1) k => W.coeff ⟨s,by omega⟩) (hUV Z T he)
  have hz : ∀ s < d, (A-B).coeff s = 0 := by
    intro s hs
    rw [H s hs.le]
    exact mul_pow_charP_coeff_zero _ hs
  change A.coeff d - B.coeff d = _
  rw [← sub_coeff_eq A B d (low_eq_of_sub_zero _ _ _ hz),H d le_rfl]
  have hw := mul_pow_charP_coeff_succ (Z^i*(-T)^j) (m := 0) (n := d)
  rw [zero_add] at hw
  have hc : (Z^i*(-T)^j).coeff 0 = Z.coeff 0^(i+j) := by
    change (constantCoeff : WittVector p k →+* k) (Z^i*(-T)^j) = _
    rw [map_mul,map_pow,map_pow]
    change Z.coeff 0^i * (-T).coeff 0^j = _
    rw [same_zero Z T he,pow_add]
  rw [hw,hc,← pow_mul]

lemma basicEnds (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H) (i : ℕ) :
    ∃ A B : MP k, i ≤ s →
      Box H p (i*p^d) A ∧ Box H p ((s-i)*p^d) B ∧
      (i=0 → A=0) ∧ (i=s → B=0) ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        MvPolynomial.eval Z.coeff A - MvPolynomial.eval T.coeff B = Z.coeff 0 ^ (s*p^d) := by
  by_cases hi : s < i
  · exact ⟨0,0,fun h => (hi.not_ge h).elim⟩
  have hz := Mesh.Box.var (k := k) p (show 0 < H by omega)
  rw [pow_zero] at hz
  by_cases h0 : i=0
  · subst i
    have hc : Box H p 1 (-X 0 : MP k) := by simpa using (Box.zero p _).sub hz
    have hw := hc.pow (s*p^d)
    rw [one_mul] at hw
    have hw' : Box H p (s*p^d) (-((-X 0)^(s*p^d)) : MP k) := by simpa using (Box.zero p _).sub hw
    refine ⟨0,_,fun _ => ⟨Box.zero p _,hw',fun _ => rfl,fun h => (hs.ne h).elim,?_⟩⟩
    intro Z T he
    rw [map_zero,map_neg,map_pow,map_neg,eval_X,zero_sub,neg_neg,← same_zero Z T he,
      show (-T).coeff 0 = -T.coeff 0 from map_neg (constantCoeff : WittVector p k →+* k) T]
  by_cases h1 : i=s
  · subst i
    have hw := hz.pow (s*p^d)
    rw [one_mul] at hw
    refine ⟨_,0,fun _ => ⟨hw,Box.zero p _,fun h => (h0 h).elim,fun _ => rfl,?_⟩⟩
    intro Z T he
    rw [map_pow,eval_X,map_zero,sub_zero]
  have hw := basic (k := k) (p := p) (d := d) (i := i) (j := s-i) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ s)] at hw
  obtain ⟨A,B,hA,hB,hAB⟩ := hw
  exact ⟨A,B,fun _ => ⟨hA.box.extend hH,hB.box.extend hH,
    fun h => (h0 h).elim,fun h => (h1 h).elim,hAB⟩⟩

end ABCHeight.InverseWitt.Spine
end

section
/-! # Tiled products of simultaneous scalar differences -/

namespace ABCHeight.InverseWitt.Spine

open Mesh Finset MvPolynomial
variable {k : Type*} [Field k] {p d H s n m u v t c : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma partition (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H) :
    ∃ L R : ℕ → MP k,
      (∀ i < s, Box H p ((i+1)*p^d) (L i) ∧ Box H p ((s-i)*p^d) (R i) ∧
        ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
          eval Z.coeff (L i) = eval T.coeff (R i)) ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        ∑ i ∈ range s, eval Z.coeff (L i) = Z.coeff 0 ^ (s*p^d) := by
  choose A B hab using basicEnds (k := k) (p := p) hs hd hH
  refine ⟨fun i => A (i+1) - A i, fun i => B (i+1) - B i, ?_, ?_⟩
  · intro i hi
    obtain ⟨ha,hb,_,_,he⟩ := hab i hi.le
    obtain ⟨ha',hb',_,_,he'⟩ := hab (i+1) hi
    refine ⟨ha'.sub (ha.mono (Nat.mul_le_mul_right _ (by omega))),
      (hb'.mono (Nat.mul_le_mul_right _ (by omega))).sub hb, ?_⟩
    intro Z T h
    rw [map_sub,map_sub]
    linear_combination he' Z T h - he Z T h
  · intro Z T h
    obtain ⟨_,_,_,hb,he⟩ := hab s le_rfl
    have ha := (hab 0 (Nat.zero_le _)).2.2.1 rfl
    simp_rw [map_sub]
    rw [sum_range_sub (fun i => eval Z.coeff (A i)),ha,map_zero,sub_zero]
    simpa only [hb rfl,map_zero,sub_zero] using he Z T h

lemma convolve (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H)
    (G : ∀ i < s, Span k p H t n m (u+(i+1)*p^d) (v+(s-i)*p^d)) :
    Span k p H (s*p^d+t) n m u v := by
  obtain ⟨L,R,hLR,hL⟩ := partition (k := k) (p := p) hs hd hH
  have Q (i : ℕ) : ∃ U V : MP k, i < s →
      Charged H p n (u+(i+1)*p^d) U ∧ Charged H p m (v+(s-i)*p^d) V ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        eval Z.coeff U - eval T.coeff V = Z.coeff 0 ^ t := by
    by_cases hi : i < s
    · obtain ⟨U,V,hUV⟩ := G i hi
      exact ⟨U,V,fun _ => hUV⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose U V hUV using Q
  refine ⟨∑ i ∈ range s, L i * U i, ∑ i ∈ range s, R i * V i, ?_, ?_, ?_⟩
  · exact Charged.sum fun i hi => Charged.mul (hLR i (mem_range.mp hi)).1
      (hUV i (mem_range.mp hi)).1
  · exact Charged.sum fun i hi => Charged.mul (hLR i (mem_range.mp hi)).2.1
      (hUV i (mem_range.mp hi)).2.1
  intro Z T h
  rw [map_sum,map_sum,← sum_sub_distrib,pow_add,← hL Z T h,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,map_mul,← (hLR i (mem_range.mp hi)).2.2 Z T h,← mul_sub,
    (hUV i (mem_range.mp hi)).2.2 Z T h]

lemma multi (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H)
    (G : ∀ j, c ≤ j → j ≤ s*c →
      Span k p H t n m (u+j*p^d) (v+((s+1)*c-j)*p^d)) :
    Span k p H (s*p^d*c+t) n m u v := by
  induction c generalizing u v with
  | zero => simpa using G 0 le_rfl (by simp)
  | succ c ih =>
    rw [Nat.mul_succ, Nat.add_comm (s*p^d*c), Nat.add_assoc]
    refine convolve hs hd hH ?_
    intro i hi
    refine ih ?_
    intro j hj hj'
    have hc : c+1 ≤ j+i+1 := by omega
    have hn : j+i+1 ≤ s*(c+1) := by rw [Nat.mul_succ]; omega
    have hw : (s+1)*(c+1)-(j+i+1) = (s-i)+((s+1)*c-j) := by
      rw [Nat.mul_succ, Nat.succ_mul]
      omega
    have hb := G _ hc hn
    rw [hw, show j+i+1 = (i+1)+j by omega,
      add_mul (i+1), add_mul (s-i), ← Nat.add_assoc u, ← Nat.add_assoc v] at hb
    exact hb

end ABCHeight.InverseWitt.Spine
end

section
/-! # Picking a prescribed high digit while retaining admissible low digits -/

namespace ABCHeight.InverseWitt.Spine

variable {p d n j i c : ℕ} [Fact p.Prime]

lemma digits (d : ℕ) :
    (¬ p ∣ n.choose j) ↔
      (¬ p ∣ (n%p^d).choose (j%p^d)) ∧ (¬ p ∣ (n/p^d).choose (j/p^d)) := by
  have hp := (Fact.out : p.Prime)
  induction d generalizing n j with
  | zero => simp [Nat.mod_one,hp.not_dvd_one]
  | succ d ih =>
    have step (N J : ℕ) : (¬ p ∣ N.choose J) ↔
        (¬ p ∣ (N%p).choose (J%p)) ∧ (¬ p ∣ (N/p).choose (J/p)) := by
      rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff (dvd_refl p),
        hp.dvd_mul, not_or]
    rw [step n j,propext (ih (n := n/p) (j := j/p)),step (n%p^(d+1)) (j%p^(d+1)),pow_succ',
      Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,and_assoc]

lemma small_digits (hj : j < p^d) :
    (¬ p ∣ n.choose j) ↔ (¬ p ∣ (n%p^d).choose j) := by
  have hp := (Fact.out : p.Prime)
  rw [digits d, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj,
    Nat.choose_zero_right, and_iff_left hp.not_dvd_one]

lemma lift_digits (hi : i*p^d ≤ n) (hc : c ≤ n/p^d%p) (hj : j < p^d)
    (h : ¬ p ∣ (n-i*p^d).choose j) :
    ¬ p ∣ n.choose (c*p^d+j) := by
  have hp := (Fact.out : p.Prime)
  have he : (n-i*p^d)%p^d = n%p^d := by
    conv => rhs; rw [← Nat.sub_add_cancel hi, Nat.add_mul_mod_self_right]
  rw [small_digits hj,he] at h
  have hc' : ¬ p ∣ (n/p^d).choose c := by
    have hu := Nat.mod_lt (n / p^d) hp.pos
    have hv : c < p^1 := by rw [pow_one]; exact hc.trans_lt hu
    rw [small_digits hv,pow_one]
    intro hd
    apply hu.not_ge
    apply hp.dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial hc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  rw [digits d, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_right _ _ (pow_pos hp.pos _), Nat.div_eq_of_lt hj, zero_add]
  exact ⟨h,hc'⟩

end ABCHeight.InverseWitt.Spine
end

section
/-! # The next digit of a truncated capacity maximizer -/

namespace ABCHeight.InverseWitt.Spine

open Finset
variable {p d t q v L c j : ℕ} [Fact p.Prime]

def Pays (p d t q v : ℕ) : Prop :=
  ∀ j, ¬ p ∣ q.choose j → lowerCapacity p (d+1) j < t*p^d → t*p^d+j ≤ q+v

omit [Fact p.Prime] in
lemma cap_skip (hj : j < p^d) :
    lowerCapacity p (d+1) j = lowerCapacity p d j := by
  rw [lowerCapacity,sum_range_succ,Nat.div_eq_of_lt hj,mul_zero,add_zero]
  rfl

omit [Fact p.Prime] in
lemma cap_bound (p d j : ℕ) :
    lowerCapacity p d j ≤ d * j := by
  apply le_trans (b := ∑ _u ∈ range d, j)
  · exact sum_le_sum fun u _ => Nat.mul_div_le j (p^u)
  · rw [sum_const,card_range,smul_eq_mul]

lemma split_large (ht : 0 < t)
    (hbig : t*p^(d+1) ≤ lowerCapacity p (d+2) (q%p^(d+1))) :
    ∃ c L, 0 < L ∧ L ≤ d+1 ∧ c ≤ q/p^d%p ∧ t*p = (d+1)*c+L := by
  have hp := (Fact.out : p.Prime)
  have hq := Nat.mod_lt q (pow_pos hp.pos (d+1))
  rw [cap_skip hq] at hbig
  let c := (t*p-1)/(d+1)
  have htp : 0 < t*p := Nat.mul_pos ht hp.pos
  have hden : 0 < d+1 := Nat.succ_pos d
  have hc : (d+1)*c ≤ t*p-1 := Nat.mul_div_le _ _
  have hrem : t*p-1 < (d+1)*c + (d+1) := by
    have hu := Nat.mod_add_div (t*p-1) (d+1)
    have hv := Nat.mod_lt (t*p-1) hden
    unfold c
    omega
  refine ⟨c,t*p-(d+1)*c,by omega,by omega,?_,by omega⟩
  have h1 := hbig.trans (cap_bound ..)
  rw [pow_succ',← mul_assoc] at h1
  have h2 := Nat.mul_le_mul_right (p^d) (show (d+1)*c ≤ t*p by omega)
  rw [mul_assoc] at h2
  have h3 := Nat.le_of_mul_le_mul_left (h2.trans h1) hden
  rw [mul_comm p] at h3
  rw [← Nat.mod_mul_right_div_self]
  exact (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr h3

lemma cap_step (hc : c < p) (hj : j < p^d) :
    lowerCapacity p (d+2) (c*p^d+j) =
      (d+1)*c*p^d + lowerCapacity p (d+1) j := by
  have hp := (Fact.out : p.Prime)
  have he : c*p^d+j < p^(d+1) := by
    have hh := Nat.mul_le_mul_right (p^d) hc
    rw [Nat.succ_mul] at hh
    rw [pow_succ']
    omega
  rw [cap_skip he, cap_skip hj, capacity_decomp, Nat.add_comm (c*p^d),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_mul_div_right _ _ (pow_pos hp.pos _),
    Nat.div_eq_of_lt hj,zero_add]
  ring

lemma cap_restrict (hL : L ≤ d+1)
    (hj : lowerCapacity p (d+1) j < L*p^d) :
    j < p^d := by
  by_contra! h
  have hv := lowerCapacity_mono p (d+1) h
  rw [capacity_pow (Nat.lt_succ_self _)] at hv
  exact hj.not_ge ((Nat.mul_le_mul_right _ hL).trans hv)

end ABCHeight.InverseWitt.Spine
end

section
/-! # The Lucas-digit condition survives subtracting paired inherited charges -/

namespace ABCHeight.InverseWitt.Spine

variable {p d t q v L c j : ℕ} [Fact p.Prime]

lemma Pays.promote (h : Pays p (d+1) t q v) (hc : c ≤ q/p^d%p)
    (ht : t*p = (d+1)*c+L) (hj : j < p^d) (hd : ¬ p ∣ q.choose j)
    (hf : lowerCapacity p (d+1) j < L*p^d) :
    (d+2)*c*p^d+L*p^d+j ≤ q+v := by
  have hp := (Fact.out : p.Prime)
  have hc' := hc.trans_lt (Nat.mod_lt _ hp.pos)
  have hb : ¬ p ∣ q.choose (c*p^d+j) := by
    refine lift_digits (i := 0) (by simp) hc hj ?_
    simpa using hd
  have hw : t*p^(d+1) = (d+1)*c*p^d+L*p^d := by
    rw [pow_succ',← mul_assoc,ht,add_mul]
  have hu := h _ hb (by rw [hw,cap_step hc' hj]; omega)
  rw [hw] at hu
  rw [show (d+2)*c*p^d = (d+1)*c*p^d+c*p^d by ring]
  omega

lemma Pays.cover (h : Pays p (d+1) t q v) (hc : c ≤ q/p^d%p)
    (ht : t*p = (d+1)*c+L) (hl : 0 < L) :
    (d+2)*c*p^d + L*p^d ≤ q+v := by
  have hp := (Fact.out : p.Prime)
  have hQ := pow_pos hp.pos d
  have hd : ¬ p ∣ q.choose 0 := by
    rw [Nat.choose_zero_right]; exact hp.not_dvd_one
  have hF : lowerCapacity p (d+1) 0 < L*p^d := by
    rw [show lowerCapacity p (d+1) 0 = 0 by simp [lowerCapacity]]
    exact Nat.mul_pos hl hQ
  exact h.promote hc ht hQ hd hF

lemma Pays.descend (h : Pays p (d+1) t q v) (hc : c ≤ q/p^d%p)
    (ht : t*p = (d+1)*c+L) (hL : L ≤ d+1) (i : ℕ) (hmax : i ≤ (d+1)*c)
    (hi : i*p^d ≤ q) :
    Pays p d L (q-i*p^d) (v-((d+2)*c-i)*p^d) := by
  intro j hj hf
  have hs := cap_restrict hL hf
  have he : (q-i*p^d)%p^d = q%p^d := by
    conv => rhs; rw [← Nat.sub_add_cancel hi, Nat.add_mul_mod_self_right]
  rw [small_digits hs,he,← small_digits hs] at hj
  have hu := h.promote hc ht hs hj hf
  have hv : i*p^d ≤ (d+2)*c*p^d := Nat.mul_le_mul_right (p^d) (hmax.trans (Nat.mul_le_mul_right c (Nat.le_succ (d+1))))
  rw [Nat.sub_mul]
  omega

end ABCHeight.InverseWitt.Spine
end

section
/-! # Constructing the scalar separation at a Lucas-digit threshold -/

namespace ABCHeight.InverseWitt.Spine

variable {k : Type*} [Field k] {p d t q v : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma coarse (ht : t ≤ d+1) (G : Pays p d t q v)
    (hsmall : lowerCapacity p (d+1) (q%p^d) < t*p^d) :
    Span k p (d+1) (t*p^d) q v 0 0 := by
  by_cases hu : t*p^d ≤ q
  · exact Span.left (by omega) (by omega)
  have hp := (Fact.out : p.Prime)
  have hq : q/p^d < t := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by omega)
  have hw : ¬ p ∣ q.choose (q%p^d) := by
    rw [small_digits (Nat.mod_lt q (pow_pos hp.pos _)), Nat.choose_self]
    exact hp.not_dvd_one
  have hc := G _ hw hsmall
  have hr := Nat.mod_add_div q (p^d)
  rw [mul_comm (p^d)] at hr
  have hh := basic (k := k) (p := p) (d := d) (i := q/p^d) (j := t-q/p^d) (by omega)
  rw [Nat.add_sub_of_le hq.le] at hh
  exact hh.shift le_rfl (by rw [zero_add]; exact Nat.div_mul_le_self _ _) (by rw [Nat.sub_mul]; omega)

theorem span_of_pays (hl : 0 < t) (ht : t ≤ d+1) (G : Pays p d t q v) :
    Span k p (d+1) (t*p^d) q v 0 0 := by
  induction d generalizing t q v with
  | zero =>
    apply coarse ht G
    simpa [lowerCapacity,Nat.mod_one] using hl
  | succ d ih =>
    by_cases h : lowerCapacity p (d+2) (q%p^(d+1)) < t*p^(d+1)
    · exact coarse ht G h
    obtain ⟨c,L,hL,hL',hc,ht'⟩ := split_large hl (not_lt.mp h)
    have hsum : t*p^(d+1) = (d+1)*p^d*c+L*p^d := by
      rw [pow_succ',← mul_assoc,ht']
      ring
    rw [hsum]
    refine multi (d := d) (by omega) le_rfl (by omega) ?_
    intro i _ hi
    change Span k p (d+2) (L*p^d) q v (0+i*p^d) (0+((d+2)*c-i)*p^d)
    have hu := G.cover hc ht' hL
    have he : i*p^d + ((d+2)*c-i)*p^d + L*p^d ≤ q+v := by
      rw [← add_mul, Nat.add_sub_of_le (hi.trans (Nat.mul_le_mul_right _ (by omega)))]
      exact hu
    by_cases hs : i*p^d ≤ q
    · by_cases hv : ((d+2)*c-i)*p^d ≤ v
      · have hb := ih hL hL' (G.descend hc ht' hL' i hi hs)
        exact hb.shift (by omega) (by omega) (by omega)
      · exact Span.left (by omega) (by omega)
    · exact Span.right (by omega) (by omega)

end ABCHeight.InverseWitt.Spine
end

section
/-! # Inserting one scalar split among coarse factors -/

namespace ABCHeight.InverseWitt.Spine

open Mesh Finset MvPolynomial
variable {k : Type*} [Field k] {p b h q v x y r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma piece_of_pays (hh : 0 < h) (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y)
    (ht : x+y+1 = (h+2)*b) (G : Pays p h 1 q v) :
    Piece k p h b (x*p^h+q) (y*p^h+v) := by
  obtain ⟨A,B,hA,hB,he⟩ := span_of_pays (k := k) (t := 1) (by decide) (by omega) G
  rw [one_mul] at he
  have H : Scalar k p h q v := ⟨A,B,hA.box,hB.box,he⟩
  let j := min (h-1) (x-b)
  let i := h-1-j
  have heq : i+j+1 = h := by unfold i j; omega
  have hi : j+b ≤ x := by unfold j; omega
  have hj : i+b ≤ y := by
    have : h * 1 ≤ h * b := Nat.mul_le_mul_left h hb
    rw [mul_one] at this
    rw [add_mul] at ht
    unfold i j
    omega
  have H' : Piece k p h 1 ((j+1)*p^h+q) ((i+1)*p^h+v) := by
    rw [← heq] at H ⊢
    exact H.insert
  let u := x-(j+b)
  let w := y-(i+b)
  have he' : u+w = h*(b-1) := by
    rw [add_mul] at ht
    rw [Nat.mul_sub,mul_one]
    unfold u w
    omega
  have H'' : Piece k p h (b-1) ((b-1+u)*p^h) ((b-1+w)*p^h) :=
    Mesh.build he'
  have hu : (j+1)*p^h+q+(b-1+u)*p^h = x*p^h+q := by
    rw [add_right_comm,← add_mul,show j+1+(b-1+u)=x by unfold u; omega]
  have hw : (i+1)*p^h+v+(b-1+w)*p^h = y*p^h+v := by
    rw [add_right_comm,← add_mul,show i+1+(b-1+w)=y by unfold w; omega]
  simpa only [hu,hw,show 1+(b-1)=b by omega] using H'.mul H''

lemma residue_piece (hh : 0 < h) (hr : r < p)
    (H : Piece k p h b x y) (hu : r+x ≤ n) (hv : r+y ≤ m) :
    RegionPoint k p h b r n m := by
  obtain ⟨Q,R,hQ,hR,hpair,hvis⟩ := H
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
  have hp : Presents p (X 0^r*Q) (inverseTerm p 0 r*R) := by
    intro U V hU hV hUV
    rw [map_mul,map_mul,inverseTerm_presents 0 r U V hU hV hUV,hpair U V hU hV hUV]
  refine ⟨_,_,Finsupp.single 0 r + Finsupp.single h b,hn.mono hu,
    fun _ e => ((hm.mono hv) _ e).2,hp.onInverse,?_,?_,?_⟩
  · rw [mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp hmem
  · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hh.ne',Finsupp.single_eq_same,zero_add]
  · rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hh.ne,
      add_zero,Nat.mod_eq_of_lt hr]

end ABCHeight.InverseWitt.Spine
end

section
/-! # A Lucas-digit sufficient condition for all Witt lengths -/

namespace ABCHeight.InverseWitt

open Mesh Finset Spine
variable {k : Type*} [Field k] {p b h r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

/-- Every digitwise subindex with capacity below the first full block
must fit in the available excess. -/
def DigitBudget (p h b r n m : ℕ) : Prop :=
  ∀ j < p^h, ¬ p ∣ (n-r).choose j → lowerCapacity p h j < p^h →
    (h+2)*(p^h*b)+2*r+j ≤ n+m

theorem digit_possible (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hn : r+p^h*b ≤ n) (hm : r+p^h*b ≤ m) (H : DigitBudget p h b r n m) :
    RegionPoint k p h b r n m := by
  have hp := (Fact.out : p.Prime)
  have hK := pow_pos hp.pos h
  have hl : b ≤ (n-r)/p^h := by
    rw [Nat.le_div_iff_mul_le hK,mul_comm]
    omega
  have ht : b ≤ (m-r)/p^h := by
    rw [Nat.le_div_iff_mul_le hK,mul_comm]
    omega
  by_cases hw : (h+2)*b ≤ (n-r)/p^h+(m-r)/p^h
  · exact grid_possible hh hb hr ⟨hl,ht,hw⟩
  have he (x : ℕ) (hx : r ≤ x) : r+(x-r)/p^h*p^h+(x-r)%p^h = x := by
    rw [add_assoc,add_comm (_ * _),mul_comm ( (x-r)/p^h ),Nat.mod_add_div]
    omega
  let a := (n-r)/p^h+(m-r)/p^h
  let q := (n-r)%p^h
  let v := (m-r)%p^h
  have hq : q < p^h := Nat.mod_lt _ hK
  have hv : v < p^h := Nat.mod_lt _ hK
  have hsum : n+m = 2*r + a*p^h + q + v := by
    have hu := he n (by omega)
    have hw' := he m (by omega)
    unfold a q v
    rw [add_mul]
    omega
  have hf : n+m < 2*r + (a+2)*p^h := by
    rw [add_mul]
    omega
  have hb' : (h+2)*b < a+2 := by
    have hz := H 0 hK (by rw [Nat.choose_zero_right]; exact hp.not_dvd_one)
      (by simpa [lowerCapacity] using hK)
    rw [mul_comm (p^h),← mul_assoc] at hz
    exact Nat.lt_of_mul_lt_mul_right (show (h+2)*b*p^h < (a+2)*p^h by omega)
  have ha : a+1 = (h+2)*b := by change ¬ (h+2)*b ≤ a at hw; omega
  have hG : Pays p h 1 q v := by
    intro j hj hF
    have hj' := cap_restrict (show 1 ≤ h+1 by omega) hF
    rw [cap_skip hj',one_mul] at hF
    have hJ := H j hj' ((small_digits hj').mpr hj) hF
    rw [mul_comm (p^h),← mul_assoc,← ha,add_mul,one_mul] at hJ
    rw [one_mul]
    omega
  apply residue_piece hh hr (piece_of_pays hh hb hl ht ha hG)
  · rw [← add_assoc]; exact (he n (by omega)).le
  · rw [← add_assoc]; exact (he m (by omega)).le

end ABCHeight.InverseWitt
end

section
/-! # Binomials below the characteristic -/

namespace ABCHeight.InverseWitt

open Finset
variable {p a u : ℕ} [Fact p.Prime]

lemma binomial_below_prime (ha : a < p) :
    (¬ p ∣ a.choose u) ↔ u ≤ a := by
  constructor
  · intro hn
    by_contra! h
    exact hn (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)
  · intro hu hd
    apply ha.not_ge
    apply (Fact.out : p.Prime).dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial hu]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

end ABCHeight.InverseWitt
end

section
/-! # The common scale of the necessary and sufficient digit bounds -/

namespace ABCHeight.InverseWitt

open Spine
variable {k : Type*} [Field k] {p b h r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

def ScaledBudget (p h b N M : ℕ) : Prop :=
  ∀ j < p^(h-1), ¬ p ∣ N.choose j → lowerCapacity p h (p*j) < p^h →
    (h+2)*(p^(h-1)*b)+j ≤ N+M

lemma scaled_possible (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hn : r+p^h*b ≤ n) (hm : r+p^h*b ≤ m)
    (H : ScaledBudget p h b ((n-r)/p) ((m-r)/p)) :
    RegionPoint k p h b r n m := by
  have hp := (Fact.out : p.Prime)
  apply digit_possible hh hb hr hn hm
  intro j hj hw hf
  have hd : (¬ p ∣ ((n-r)%p).choose (j%p)) ∧ ¬ p ∣ ((n-r)/p).choose (j/p) := by
    simpa only [digits (p := p) (n := n-r) (j := j) 1,pow_one] using hw
  have hres := (binomial_below_prime (Nat.mod_lt _ hp.pos)).mp hd.1
  have hu : j/p < p^(h-1) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,← pow_succ,Nat.sub_add_cancel hh]
    exact hj
  have hF := (lowerCapacity_mono p h (Nat.mul_div_le j p)).trans_lt hf
  have hx := Nat.mul_le_mul_left p (H _ hu hd.2 hF)
  rw [mul_add,mul_left_comm p (h+2),← mul_assoc p,← pow_succ',
    Nat.sub_add_cancel hh,mul_add p] at hx
  have hwj := Nat.mod_add_div j p
  have hwn := Nat.mod_add_div (n-r) p
  have hwm := Nat.mul_div_le (m-r) p
  omega

end ABCHeight.InverseWitt
end

section
/-! # A necessary inequality for a surviving coefficient -/

namespace ABCHeight.InverseWitt.Spine

variable {p A j d : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma binom_le (hj : ¬ p ∣ A.choose j) : j ≤ A := by
  by_contra! h
  exact hj (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)

end ABCHeight.InverseWitt.Spine
end

section
/-! # Removing the high digits -/

namespace ABCHeight.InverseWitt.Spine

variable {p b h N A j a x d : ℕ} [Fact p.Prime]

lemma low_remove (hn : N = p^h*b+(x+A)) (hj : j < p^h) (hd : ¬ p ∣ N.choose j) :
    ¬ p ∣ (x+A).choose j := by
  rw [small_digits hj,hn,add_comm (p^h*b),Nat.add_mul_mod_self_left,
    ← small_digits hj] at hd
  exact hd

end ABCHeight.InverseWitt.Spine
end

section
/-! # Appending a base-p digit -/

namespace ABCHeight.InverseWitt.Spine

variable {p b h N M c d j : ℕ} [Fact p.Prime]

lemma mod_digit (p d N : ℕ) :
    N%p^(d+1) = N%p^d + p^d * (N/p^d%p) := by
  rw [← Nat.mod_add_div (N%p^(d+1)) (p^d),pow_succ,
    Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]

end ABCHeight.InverseWitt.Spine
end

section
/-! # The largest base-p subindex below a cutoff, one digit at a time -/

namespace ABCHeight.InverseWitt.Spine

variable {p b d N U V : ℕ} [Fact p.Prime]

def greedy (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, N, U =>
    if N/p^d%p < U/p^d then N%p^(d+1)
    else p^d*(U/p^d) + greedy p d N (U%p^d)

lemma div_prime (hV : V < p^(d+1)) : V/p^d < p := by
  have hp := (Fact.out : p.Prime)
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
  rwa [← pow_succ']

lemma high_digit (hV : V < p^(d+1)) :
    (¬ p ∣ N.choose V) ↔ (¬ p ∣ N.choose (V%p^d)) ∧ V/p^d ≤ N/p^d%p := by
  have hp := (Fact.out : p.Prime)
  rw [digits d,← small_digits (n := N) (d := d) (Nat.mod_lt V (pow_pos hp.pos _)),
    small_digits (d := 1) (show V/p^d < p^1 by rw [pow_one]; exact div_prime hV),
    pow_one,binomial_below_prime (Nat.mod_lt _ hp.pos)]

lemma greedy_max (N : ℕ) (hU : U < p^d) :
    greedy p d N U ≤ U ∧ (¬ p ∣ N.choose (greedy p d N U)) ∧
    ∀ j ≤ U, ¬ p ∣ N.choose j → j ≤ greedy p d N U := by
  have hp := (Fact.out : p.Prime)
  induction d generalizing U with
  | zero =>
    rw [pow_zero] at hU
    rw [greedy,Nat.choose_zero_right]
    exact ⟨by omega,hp.not_dvd_one,fun j hj _ => by omega⟩
  | succ d ih =>
    have hQ := pow_pos hp.pos d
    have hu := Nat.mod_add_div U (p^d)
    rw [greedy]
    split
    · next h =>
      have hN := Nat.mod_lt N hQ
      have hnn : 0 ≤ U%p^d := Nat.zero_le _
      have hd := Nat.mul_le_mul_left (p^d) h
      rw [Nat.mul_succ] at hd
      refine ⟨by rw [mod_digit]; omega,?_,?_⟩
      · rw [small_digits (Nat.mod_lt N (pow_pos hp.pos _)),Nat.choose_self]
        exact hp.not_dvd_one
      · intro j hj hw
        exact binom_le ((small_digits (hj.trans_lt hU)).mp hw)
    · next h =>
      obtain ⟨hv,hn,hw⟩ := ih (Nat.mod_lt U hQ)
      have hr := Nat.mod_lt U hQ
      have hG := hv.trans_lt hr
      have hm : p^d*(U/p^d)+greedy p d N (U%p^d) ≤ U := by omega
      refine ⟨hm,?_,?_⟩
      · rw [high_digit (hm.trans_lt hU), add_comm (_ * _),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hG,
          Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hG, zero_add]
        exact ⟨hn,not_lt.mp h⟩
      · intro j hj hb
        have hju : j/p^d ≤ U/p^d := Nat.div_le_div_right hj
        have hj' := Nat.mod_add_div j (p^d)
        rcases hju.eq_or_lt with he|hl
        · rw [he] at hj'
          have hl := hw (j%p^d) (by omega) ((high_digit (hj.trans_lt hU)).mp hb).1
          omega
        · have hh := Nat.mul_le_mul_left (p^d) hl
          rw [Nat.mul_succ] at hh
          have hr' := Nat.mod_lt j hQ
          omega

end ABCHeight.InverseWitt.Spine
end

section
/-! # Replacing all subindices by one greedy maximum -/

namespace ABCHeight.InverseWitt.Spine

variable {p b d h U x y a N M : ℕ}

def Threshold (p h U : ℕ) : Prop :=
  U < p^(h-1) ∧ lowerCapacity p h (p*U) < p^h ∧ p^h ≤ lowerCapacity p h (p*(U+1))

lemma Threshold.at_index (H : Threshold p h U) :
    lowerCapacity p h (p*x) < p^h ↔ x ≤ U := by
  constructor
  · intro hx
    by_contra! hlt
    exact hx.not_ge (H.2.2.trans (lowerCapacity_mono p h (Nat.mul_le_mul_left _ hlt)))
  · intro hx
    exact (lowerCapacity_mono p h (Nat.mul_le_mul_left _ hx)).trans_lt H.2.1

variable [Fact p.Prime]

lemma Threshold.scaled (H : Threshold p h U) :
    ScaledBudget p h b N M ↔
      (h+2)*(p^(h-1)*b)+greedy p (h-1) N U ≤ N+M := by
  obtain ⟨hl,hu,hw⟩ := greedy_max N H.1
  constructor
  · intro G
    exact G _ (hl.trans_lt H.1) hu (H.at_index.mpr hl)
  · intro G j _ hj hf
    exact (Nat.add_le_add_left (hw j (H.at_index.mp hf) hj) _).trans G

end ABCHeight.InverseWitt.Spine
end
