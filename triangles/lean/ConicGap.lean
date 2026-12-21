import SumCoordinates

/-!
# An elementary spacing estimate on diagonal conics

For two sums with the same three squarefree parts the mixed products
sqrt(aa'), sqrt(bb'), sqrt(cc') are integers U, V, W. If the two
ratios a/c differ, then W-U-V is positive. Its size bounds the
distance between the ratios from below.
-/

namespace TriangleCount

open FreshFactor (sf)
open TriangleKernel (root)

variable {u v w : Pair} {a b c d X Y Z H R : ℕ}

noncomputable section

def mixed (a b : ℕ) := sf a * root a * root b

theorem mixed_sq (h : sf a=sf b) : mixed a b ^ 2 = a*b := by
  calc
    _ = (root a ^ 2*sf a)*(root b ^ 2*sf b) := by unfold mixed; rw [h]; ring
    _ = _ := by rw [TriangleKernel.decompose,TriangleKernel.decompose]

def defect (u v : Pair) :=
  mixed (C u) (C v) - (mixed (A u) (A v)+mixed (B u) (B v))

private theorem strict_amgm (h : a < b) (he : X^2=a*b) : 2*X<a+b := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  have hp : (0:ℤ) < ((a:ℤ)-b)^2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne))
  zify at he ⊢
  linarith only [he,hp]

private theorem mixed_lt (hx : X^2=a*c) (hy : Y^2=b*d)
    (hz : Z^2=(a+b)*(c+d)) (h : a*(c+d)<c*(a+b)) : X+Y<Z := by
  have hd : a*d < c*b := by linarith only [h]
  have hp := strict_amgm (X := X*Y) hd (by rw [mul_pow,hx,hy]; ring)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  linarith only [hx,hy,hz,hp]

private theorem cross_le {r s : ℕ} (ht : X^2=a*b) (hz : Z^2=r*s)
    (h : a*s ≤ b*r) : a*s ≤ X*Z := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (a*s)*(a*s) := sq _
    _ ≤ (a*s)*(b*r) := Nat.mul_le_mul_left _ h
    _ = (X*Z)^2 := by rw [mul_pow,ht,hz]; ring

theorem mixed_products (hs : key sf u=key sf v) :
    mixed (A u) (A v)^2=A u*A v ∧ mixed (B u) (B v)^2=B u*B v ∧
    mixed (C u) (C v)^2=C u*C v := by
  simp only [key,Prod.mk.injEq] at hs
  exact ⟨mixed_sq hs.1,mixed_sq hs.2.1,mixed_sq hs.2.2⟩

theorem delta_pos (hs : key sf u=key sf v)
    (hlt : A u*C v < A v*C u) : 0 < defect u v := by
  obtain ⟨hx,hy,hz⟩ := mixed_products hs
  exact Nat.sub_pos_of_lt (mixed_lt hx hy hz hlt)

theorem conic_gap (hu : Valid H u) (hv : Valid H v) (hs : key sf u=key sf v)
    (hlt : A u*C v < A v*C u) (hd : R ∣ defect u v) : Gap A C R (1*H) u v := by
  let X := mixed (A u) (A v)
  let Y := mixed (B u) (B v)
  let Z := mixed (C u) (C v)
  obtain ⟨hx,hy,hz⟩ := mixed_products hs
  have h₁ : A u*C v ≤ X*Z := cross_le hx hz hlt.le
  have h₂ : B v*C u ≤ Y*Z := by
    apply cross_le (hy.trans (mul_comm ..)) (hz.trans (mul_comm ..))
    unfold C at hlt ⊢
    linarith only [hlt]
  have h₃ : R+(X+Y) ≤ Z := by
    have := Nat.le_of_dvd (delta_pos hs hlt) hd
    exact Nat.add_le_of_le_sub (mixed_lt hx hy hz hlt).le this
  have h₄ : Z ≤ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq H]
    exact hz.le.trans (Nat.mul_le_mul hu.bound hv.bound)
  have he : R*Z+A u*C v ≤ A v*C u := by
    have hh := Nat.mul_le_mul_right Z h₃
    change Z^2 = C u*C v at hz
    unfold C at h₁ h₂ hz ⊢
    linarith only [hh,h₁,h₂,hz]
  unfold Gap
  rw [one_mul]
  calc
    _ = R*Z^2 + H*(A u*C v) := by rw [show Z^2=C u*C v from hz]; ring
    _ ≤ R*Z*H + H*(A u*C v) := by rw [sq,mul_assoc R]; gcongr
    _ = H*(R*Z + A u*C v) := by ring
    _ ≤ H*(A v*C u) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

end

open UniqueFactorizationMonoid

noncomputable section

private theorem mixed_flip (h : sf a=sf b) : mixed a b=mixed b a := by
  unfold mixed
  rw [h]
  ring

private theorem mixed_self (a : ℕ) : mixed a a = a := by
  unfold mixed
  rw [mul_assoc,← sq,mul_comm,TriangleKernel.decompose]

theorem mixed_le (hu : Valid H u) (hv : Valid H v) (hs : key sf u=key sf v) :
    mixed (A u) (A v)+mixed (B u) (B v) ≤ mixed (C u) (C v) := by
  by_cases h : u=v
  · subst v
    rw [mixed_self,mixed_self,mixed_self]
    exact le_rfl
  rcases lt_or_gt_of_ne (hu.distinct hv h) with hlt|hlt
  · have hpos := delta_pos hs hlt
    unfold defect at hpos
    omega
  · have hh := delta_pos hs.symm hlt
    simp only [key,Prod.mk.injEq] at hs
    rw [mixed_flip hs.1,mixed_flip hs.2.1,mixed_flip hs.2.2]
    unfold defect at hh
    omega

private theorem mixed_prod (h : sf a=sf b) (h' : sf b=sf c) :
    mixed a c * mixed b c = mixed a b * c := by
  calc
    _ = mixed a b * (root c ^ 2*sf c) := by unfold mixed; rw [h,h']; ring
    _ = _ := by rw [TriangleKernel.decompose]

section Field

variable {F : Type} [Field F]

private theorem signs {x y u v : F} (h : x^2=y^2) (h' : u^2=v^2)
    (he : x=y ↔ u=v) : x*u=y*v := by
  by_cases hx : x=y
  · rw [hx,he.mp hx]
  · have hx' := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hx
    have hu := (sq_eq_sq_iff_eq_or_eq_neg.mp h').resolve_left (mt he.mpr hx)
    rw [hx',hu,neg_mul_neg]

private theorem zero_sq {a : F} (h : a^2=0) : a=0 := by
  by_contra hn
  exact pow_ne_zero _ hn h

/-- At each prime of the product of the squarefree parts one coordinate
vanishes. The other two give at most two choices of sign. -/
private theorem compatible
    {a b a' b' r s x y z x' y' z' U V W : F}
    (hx : x^2=a*r) (hy : y^2=b*s) (hz : z^2=(a+b)*(r+s))
    (hx' : x'^2=a'*r) (hy' : y'^2=b'*s) (hz' : z'^2=(a'+b')*(r+s))
    (hU : U^2=a*a') (hV : V^2=b*b') (hW : W^2=(a+b)*(a'+b'))
    (gu : x*x'=U*r) (gv : y*y'=V*s) (gw : z*z'=W*(r+s))
    (he : x+y=z ↔ x'+y'=z')
    (h0 : (a=0 ∧ a'=0 ∧ r=0 ∧ s≠0) ∨ (b=0 ∧ b'=0 ∧ s=0 ∧ r≠0) ∨
      (a+b=0 ∧ a'+b'=0 ∧ r+s=0 ∧ r≠0)) : U+V=W := by
  rcases h0 with ⟨rfl,rfl,rfl,hs⟩|⟨rfl,rfl,rfl,hr⟩|⟨ha,hb,hc,hr⟩
  · simp only [zero_mul,zero_add] at hx hx' hU hz hz' gw
    rw [zero_sq hx,zero_sq hx',zero_add,zero_add] at he
    rw [zero_sq hU,zero_add]
    apply mul_right_cancel₀ hs
    rw [← gv,← gw]
    exact signs (hy.trans hz.symm) (hy'.trans hz'.symm) he
  · simp only [zero_mul,add_zero] at hy hy' hV hz hz' gw
    rw [zero_sq hy,zero_sq hy',add_zero,add_zero] at he
    rw [zero_sq hV,add_zero]
    apply mul_right_cancel₀ hr
    rw [← gu,← gw]
    exact signs (hx.trans hz.symm) (hx'.trans hz'.symm) he
  · rw [ha,zero_mul] at hz hW
    rw [hb,zero_mul] at hz'
    rw [zero_sq hz,zero_sq hz',add_eq_zero_iff_eq_neg,add_eq_zero_iff_eq_neg] at he
    have hb₁ := eq_neg_of_add_eq_zero_right ha
    have hb₂ := eq_neg_of_add_eq_zero_right hb
    have hs := eq_neg_of_add_eq_zero_right hc
    rw [hb₁,hs,neg_mul_neg] at hy
    rw [hb₂,hs,neg_mul_neg] at hy'
    have hxy := signs (x := x) (y := -y) (u := x') (v := -y')
      (by rw [neg_sq,hx,hy]) (by rw [neg_sq,hx',hy']) he
    rw [neg_mul_neg,gu,gv,hs,mul_neg] at hxy
    rw [zero_sq hW]
    exact add_eq_zero_iff_eq_neg.mpr (mul_right_cancel₀ hr (by rw [neg_mul,hxy]))

end Field

end

noncomputable section

def label (u w : Pair) : ℕ := (triple sf u).gcd (defect u w)

private theorem label_prime {p : ℕ} (hu : Valid H u) (hw : Valid H w)
    (hs : key sf u=key sf w) (hp : p ∣ triple sf u) :
    p ∣ label u w ↔
      (mixed (A u) (A w) : ZMod p)+mixed (B u) (B w)=mixed (C u) (C w) := by
  have he : p ∣ label u w ↔ p ∣ defect u w :=
    ⟨fun h => h.trans (Nat.gcd_dvd_right ..),fun h => Nat.dvd_gcd hp h⟩
  rw [he,← ZMod.natCast_eq_zero_iff,defect,Nat.cast_sub (mixed_le hu hw hs),Nat.cast_add,
    sub_eq_zero,eq_comm]

private theorem sf_dvd (a : ℕ) : sf a ∣ a :=
  ⟨root a ^ 2,by rw [mul_comm,TriangleKernel.decompose]⟩

private theorem triple_sf_eq (h : key sf u=key sf v) : triple sf u = triple sf v := by
  simp only [key,Prod.mk.injEq] at h
  rw [triple,triple,h.1,h.2.1,h.2.2]

private theorem vanishes {p : ℕ} (hp : p.Prime) (hw : Valid H w)
    (huw : key sf u = key sf w) (hvw : key sf v = key sf w)
    (hd : p ∣ triple sf u) :
    ((A u : ZMod p)=0 ∧ (A v : ZMod p)=0 ∧ (A w : ZMod p)=0 ∧ (B w : ZMod p)≠0) ∨
    ((B u : ZMod p)=0 ∧ (B v : ZMod p)=0 ∧ (B w : ZMod p)=0 ∧ (A w : ZMod p)≠0) ∨
    ((C u : ZMod p)=0 ∧ (C v : ZMod p)=0 ∧ (C w : ZMod p)=0 ∧ (A w : ZMod p)≠0) := by
  simp only [ZMod.natCast_eq_zero_iff,ne_eq]
  simp only [key,Prod.mk.injEq] at huw hvw
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · have h' := (huw.1 ▸ h : p ∣ sf (A w)).trans (sf_dvd _)
      refine Or.inl ⟨h.trans (sf_dvd _),?_,h',?_⟩
      · exact dvd_trans (show p ∣ sf (A v) by rw [hvw.1,← huw.1]; exact h) (sf_dvd _)
      · exact fun he => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h' he hw.cop
    · have h' := (huw.2.1 ▸ h : p ∣ sf (B w)).trans (sf_dvd _)
      refine Or.inr (Or.inl ⟨h.trans (sf_dvd _),?_,h',?_⟩)
      · exact dvd_trans (show p ∣ sf (B v) by rw [hvw.2.1,← huw.2.1]; exact h) (sf_dvd _)
      · exact fun he => Nat.not_coprime_of_dvd_of_dvd hp.one_lt he h' hw.cop
  · have h' := (huw.2.2 ▸ h : p ∣ sf (C w)).trans (sf_dvd _)
    refine Or.inr (Or.inr ⟨h.trans (sf_dvd _),?_,h',?_⟩)
    · exact dvd_trans (show p ∣ sf (C v) by rw [hvw.2.2,← huw.2.2]; exact h) (sf_dvd _)
    · exact fun he => Nat.not_coprime_of_dvd_of_dvd hp.one_lt he h' hw.left

private theorem mixed_times (h : key sf u=key sf v) (h' : key sf v=key sf w) :
    mixed (A u) (A w)*mixed (A v) (A w) = mixed (A u) (A v)*A w ∧
    mixed (B u) (B w)*mixed (B v) (B w) = mixed (B u) (B v)*B w ∧
    mixed (C u) (C w)*mixed (C v) (C w) = mixed (C u) (C v)*C w := by
  simp only [key,Prod.mk.injEq] at h h'
  exact ⟨mixed_prod h.1 h'.1,mixed_prod h.2.1 h'.2.1,mixed_prod h.2.2 h'.2.2⟩

theorem local_defect {p : ℕ} (hu : Valid H u) (hv : Valid H v) (hw : Valid H w)
    (huw : key sf u=key sf w) (hvw : key sf v=key sf w)
    (hl : label u w=label v w) (hp : p.Prime) (hd : p ∣ triple sf u) :
    p ∣ defect u v := by
  letI : Fact p.Prime := ⟨hp⟩
  have huv := huw.trans hvw.symm
  have hd' := hd.trans (dvd_of_eq (triple_sf_eq huv))
  have hs := (label_prime hu hw huw hd).symm.trans
    ((iff_of_eq (congrArg (fun z => p ∣ z) hl)).trans (label_prime hv hw hvw hd'))
  obtain ⟨h₁,h₂,h₃⟩ := mixed_products huw
  obtain ⟨h₄,h₅,h₆⟩ := mixed_products hvw
  obtain ⟨h₇,h₈,h₉⟩ := mixed_products huv
  obtain ⟨g₁,g₂,g₃⟩ := mixed_times huv hvw
  have hm := vanishes hp hw huw hvw hd
  rw [← ZMod.natCast_eq_zero_iff,defect,Nat.cast_sub (mixed_le hu hv huv),Nat.cast_add,
    sub_eq_zero,eq_comm]
  apply compatible (a := (A u : ZMod p)) (b := B u) (a' := A v) (b' := B v)
      (r := A w) (s := B w) _ _ _ _ _ _ _ _ _ _ _ _ hs
  · simpa only [C,Nat.cast_add] using hm
  all_goals
    norm_cast
    apply congrArg
    assumption

theorem Valid.sf_squarefree (hu : Valid H u) : Squarefree (triple sf u) := by
  have hc := Nat.Coprime.of_dvd (sf_dvd _) (sf_dvd _) hu.cop
  have ha := Nat.Coprime.of_dvd (sf_dvd _) (sf_dvd _) hu.left
  have hb := Nat.Coprime.of_dvd (sf_dvd _) (sf_dvd _) hu.right
  have hf (m : ℕ) : Squarefree (sf m) := by
    obtain ⟨_,_,hh⟩ := TriangleKernel.representation m
    exact hh
  exact (Nat.squarefree_mul (ha.mul_left hb)).mpr
    ⟨(Nat.squarefree_mul hc).mpr ⟨hf _,hf _⟩,hf _⟩

theorem matching_gap (hu : Valid H u) (hv : Valid H v) (hw : Valid H w)
    (huw : key sf u=key sf w) (hvw : key sf v=key sf w)
    (hl : label u w=label v w) (hlt : A u*C v < A v*C u) :
    Gap A C (triple sf u) (1*H) u v := by
  have hs := huw.trans hvw.symm
  apply conic_gap hu hv hs hlt
  exact support_bound hu.sf_squarefree (delta_pos hs hlt)
    (fun p hp hd => local_defect hu hv hw huw hvw hl hp hd)

end

end TriangleCount

#print axioms TriangleCount.mixed_sq
#print axioms TriangleCount.delta_pos
#print axioms TriangleCount.conic_gap
#print axioms TriangleCount.mixed_le
#print axioms TriangleCount.local_defect
#print axioms TriangleCount.matching_gap
