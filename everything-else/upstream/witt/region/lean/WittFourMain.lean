import WittFourLower

/-!
# The complete inverse-weight frontier at Witt length four

The necessary and sufficient inequalities hold at all prime characteristics,
for every positive highest exponent and every zeroth-coordinate residue.
For the necessity statement the opposite polynomial is unrestricted in the
number of coordinates. For the construction both expressions fit length four.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial
variable {p b r n m : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]

def FourPossible (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    (b r n m : ℕ) : Prop :=
  ∃ (Q R : MP k) (z : Exp),
    SlotBound p n Q ∧ (∀ y ∈ R.support, wt p y ≤ m) ∧
    OnInverse p Q R ∧ z ∈ Q.support ∧ z 2 = b ∧ z 0%p = r

theorem four_construct (hb : 0 < b)
    (H : FourBounds p b ((n-r)/p) ((m-r)/p)) :
    ∃ (Q R : MP k) (z : Exp),
      SlotBound p n Q ∧ SlotBound p m R ∧ Presents p Q R ∧
      z ∈ Q.support ∧ z = Finsupp.single 0 r + Finsupp.single 2 b := by
  obtain ⟨Q,R,v,w,hv,_,hQ,hR,he,hA,_⟩ := axis_of_bounds (k := k) H
  have hmem : Finsupp.single 2 b ∈ Q.support := by
    apply highAxis_detects
    rw [hA,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    exact hv
  have h0 := SlotBound.var (k := k) p (by decide : 0 < 3)
  have h0' := oppCoord_bound (p := p) (k := k) (by decide : 0 < 3)
  simp only [pow_zero,zero_add,mul_one] at h0 h0'
  have hn := (h0.pow r).mul hQ
  have hm := (h0'.pow r).mul hR
  rw [one_mul] at hn hm
  have hp := (Fact.out : p.Prime).pos
  have hr {u : ℕ} (h : p*b ≤ (u-r)/p) : r+p*((u-r)/p) ≤ u := by
    have hu := Nat.mul_div_le (u-r) p
    have hv' : 0 < (u-r)/p := lt_of_lt_of_le (Nat.mul_pos hp hb) h
    have : 0 < p*((u-r)/p) := Nat.mul_pos hp hv'
    omega
  refine ⟨_,_,_,hn.mono (hr H.1),hm.mono (hr H.2.1),?_,?_,rfl⟩
  · intro U V hu hv' hUV
    rw [map_mul,map_mul,map_pow,map_pow,oppCoord_presents p 0 U V hu hv' hUV,
      he U V hu hv' hUV]
  · rw [mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp hmem

theorem four_iff (hb : 0 < b) (hr : r < p) :
    FourPossible k p b r n m ↔ FourBounds p b ((n-r)/p) ((m-r)/p) := by
  constructor
  · rintro ⟨Q,R,z,hQ,hm,he,hz,hb',hr'⟩
    have H := four_upper (Q := Q) (fun _ h => (hQ _ h).1)
      (fun _ h => (hQ _ h).2) hm he hz
    rwa [hb',hr'] at H
  · intro H
    obtain ⟨Q,R,z,hQ,hR,he,hz,hz'⟩ := four_construct (k := k) hb H
    refine ⟨Q,R,z,hQ,fun _ h => (hR _ h).2,he.onInverse,hz,?_,?_⟩
    · rw [hz',Finsupp.add_apply,Finsupp.single_eq_of_ne (show (2:ℕ) ≠ 0 by decide),
        Finsupp.single_eq_same,zero_add]
    · rw [hz',Finsupp.add_apply,Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0:ℕ) ≠ 2 by decide),add_zero,Nat.mod_eq_of_lt hr]

def FourDigits (p b n m : ℕ) : Prop :=
  b ≤ n / p ∧ b ≤ m / p ∧
   (4*b ≤ n / p+m / p ∨
     (n / p+m / p+1 = 4*b ∧ p+(p-1)/2 ≤ n%p+m%p))

lemma four_digits : FourBounds p b n m ↔ FourDigits p b n m := by
  have hp := (Fact.out : p.Prime).pos
  have hu := Nat.mod_lt n hp
  have hv := Nat.mod_lt m hp
  have he : n+m = p*(n/p+m/p) + n%p + m%p := by
    rw [mul_add]
    have hn := Nat.mod_add_div n p
    have hm := Nat.mod_add_div m p
    omega
  rw [FourBounds,FourDigits,Nat.le_div_iff_mul_le hp,Nat.le_div_iff_mul_le hp,
    mul_comm b p,mul_left_comm 4 p]
  by_cases hh : 4*b ≤ n/p+m/p
  · have := Nat.mul_le_mul_left p hh
    omega
  have hs := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (lt_of_not_ge hh))
  rw [Nat.mul_succ] at hs
  by_cases heq : n/p+m/p+1 = 4*b
  · have ht := congrArg (p * ·) heq
    rw [Nat.mul_add,mul_one] at ht
    omega
  · have ht := Nat.mul_le_mul_left p (show n/p+m/p+2 ≤ 4*b by omega)
    rw [mul_add,mul_two] at ht
    omega

theorem four_digit_iff (hb : 0 < b) (hr : r < p) :
    FourPossible k p b r n m ↔ FourDigits p b ((n-r)/p) ((m-r)/p) :=
  (four_iff hb hr).trans four_digits

end ABCHeight.WittArc
