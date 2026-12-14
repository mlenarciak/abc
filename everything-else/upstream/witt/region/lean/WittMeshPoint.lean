import WittMeshBuild

/-! # Exact attainability on the full grid of p^h multiples -/

noncomputable section
namespace ABCHeight.WittArc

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

end ABCHeight.WittArc
