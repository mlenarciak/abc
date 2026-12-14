import WittSpineScalar

/-! # Inserting one scalar split among coarse factors -/

noncomputable section
namespace ABCHeight.WittArc.Spine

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

end ABCHeight.WittArc.Spine
