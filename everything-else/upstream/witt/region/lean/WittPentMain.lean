import WittPentProducts

/-!
# The complete two-degree region for five Witt coordinates

The first pair is taken in the four nonconstant coordinates of a
principal unit. Its opposite may use arbitrarily many coordinates.
Sufficiency always uses the same four coordinates on the opposite side.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial Pent
variable {p b r n m : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

def FivePossible (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    (b r n m : ℕ) : Prop :=
  ∃ (Q R : MP k) (z : Exp),
    (∀ y ∈ Q.support, Fits 4 y ∧ wt p y ≤ n) ∧ (∀ y ∈ R.support, wt p y ≤ m) ∧
    OnInverse p Q R ∧ z ∈ Q.support ∧ z 3 = b ∧ z 0%p = r

theorem five_construct (hb : 0 < b)
    (H : Region p b ((n-r)/p) ((m-r)/p)) :
    ∃ (Q R : MP k) (z : Exp),
      (∀ y ∈ Q.support, Fits 4 y ∧ wt p y ≤ n) ∧
      (∀ y ∈ R.support, Fits 4 y ∧ wt p y ≤ m) ∧ Presents p Q R ∧
      z ∈ Q.support ∧ z = Finsupp.single 0 r + Finsupp.single 3 b := by
  obtain ⟨Q,R,v,hv,hQ,hR,he,hA⟩ := of_region (k := k) hb H
  have hmem : Finsupp.single 3 b ∈ Q.support := by
    apply testLine_detects
    rw [visible_testLine hA,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    exact hv
  have h0 := Box.var (k := k) p (by decide : 0 < 4)
  have h0' := box_opp (p := p) (k := k) (by decide : 0 < 4)
  simp only [pow_zero,zero_add,mul_one] at h0 h0'
  have hn := (h0.pow r).mul hQ
  have hm := (h0'.pow r).mul hR
  rw [one_mul] at hn hm
  have hp := (Fact.out : p.Prime).pos
  have hr {u : ℕ} (h : p^2*b ≤ (u-r)/p) : r+p*((u-r)/p) ≤ u := by
    have hu := Nat.mul_div_le (u-r) p
    have hv' : 0 < (u-r)/p := lt_of_lt_of_le (Nat.mul_pos (pow_pos hp _) hb) h
    have : 0 < p*((u-r)/p) := Nat.mul_pos hp hv'
    omega
  refine ⟨_,_,_,hn.mono (hr H.1),hm.mono (hr H.2.1),?_,?_,rfl⟩
  · intro U V hu hv' hUV
    rw [map_mul,map_mul,map_pow,map_pow,oppCoord_presents p 0 U V hu hv' hUV,
      he U V hu hv' hUV]
  · rw [mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp hmem

theorem five_iff (hb : 0 < b) (hr : r < p) :
    FivePossible k p b r n m ↔ Region p b ((n-r)/p) ((m-r)/p) := by
  constructor
  · rintro ⟨Q,R,z,hQ,hm,he,hz,hb',hr'⟩
    have H := lucas_upper (Q := Q) (h := 3) (by decide) (fun _ h => (hQ _ h).1)
      (fun _ h => (hQ _ h).2) hm he hz
    rw [hb',hr'] at H
    exact ⟨H.five.1,H.five.2.1,H.five.price⟩
  · intro H
    obtain ⟨Q,R,z,hQ,hR,he,hz,hz'⟩ := five_construct (k := k) hb H
    refine ⟨Q,R,z,hQ,fun _ h => (hR _ h).2,he.onInverse,hz,?_,?_⟩
    · rw [hz',Finsupp.add_apply,Finsupp.single_eq_of_ne (show (3:ℕ) ≠ 0 by decide),
        Finsupp.single_eq_same,zero_add]
    · rw [hz',Finsupp.add_apply,Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0:ℕ) ≠ 3 by decide),add_zero,Nat.mod_eq_of_lt hr]

end ABCHeight.WittArc
