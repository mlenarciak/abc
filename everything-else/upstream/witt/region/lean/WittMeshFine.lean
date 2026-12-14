import WittMeshProducts

/-! # Exact attainability on every grid whose scale meets the scalar condition -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial Mesh
variable {k : Type*} [Field k] {p b h u v n m r d : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

def FineGrid (p h d b r n m : ℕ) : Prop :=
  p^(h-d)*b ≤ (n-r)/p^d ∧ p^(h-d)*b ≤ (m-r)/p^d ∧
    (h+2)*(p^(h-d)*b) ≤ (n-r)/p^d+(m-r)/p^d

theorem fine_construct (hd : d ≤ h) (hh : p^(h-d) ≤ d+1)
    (hb : 0 < b) (H : FineGrid p h d b r n m) :
    ∃ (Q R : MP k) (z : Exp),
      (∀ y ∈ Q.support, Fits (h+1) y ∧ wt p y ≤ n) ∧
      (∀ y ∈ R.support, Fits (h+1) y ∧ wt p y ≤ m) ∧ Presents p Q R ∧
      z ∈ Q.support ∧ z = Finsupp.single 0 r + Finsupp.single h b := by
  obtain ⟨hl,hr,ht⟩ := H
  rw [add_mul,← mul_assoc h] at ht
  let u := min (h*p^(h-d)*b) ((n-r)/p^d-p^(h-d)*b)
  let v := h*p^(h-d)*b-u
  have he : u+v = h*p^(h-d)*b := by unfold v u; omega
  have hu : p^(h-d)*b+u ≤ (n-r)/p^d := by unfold u; omega
  have hv : p^(h-d)*b+v ≤ (m-r)/p^d := by unfold v u; omega
  obtain ⟨Q,R,hQ,hR,hpair,hvis⟩ := Mesh.many (k := k) hd hh he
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
  have hle {t w : ℕ} (htw : p^(h-d)*b+t ≤ (w-r)/p^d) :
      r+(p^h*b+t*p^d) ≤ w := by
    have hp := (Fact.out : p.Prime).pos
    have hw := (Nat.le_div_iff_mul_le (pow_pos hp d)).mp htw
    rw [add_mul,mul_right_comm (p^(h-d)) b,← pow_add,Nat.sub_add_cancel hd] at hw
    have hpos : 0 < p^h*b := Nat.mul_pos (pow_pos hp h) hb
    omega
  refine ⟨_,_,_,hn.mono (hle hu),hm.mono (hle hv),?_,?_,rfl⟩
  · intro U V hU hV hUV
    rw [map_mul,map_mul,inverseTerm_presents 0 r U V hU hV hUV,hpair U V hU hV hUV]
  · rw [mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp hmem

theorem fine_possible (hd : d ≤ h) (hrm : p^(h-d) ≤ d+1)
    (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (H : FineGrid p h d b r n m) : RegionPoint k p h b r n m := by
  obtain ⟨Q,R,z,hQ,hR,he,hz,hz'⟩ := fine_construct (k := k) hd hrm hb H
  refine ⟨Q,R,z,hQ,fun _ h => (hR _ h).2,he.onInverse,hz,?_,?_⟩
  · rw [hz',Finsupp.add_apply,Finsupp.single_eq_of_ne hh.ne',Finsupp.single_eq_same,zero_add]
  · rw [hz',Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hh.ne,
      add_zero,Nat.mod_eq_of_lt hr]

end ABCHeight.WittArc
