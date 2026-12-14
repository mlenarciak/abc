import WittTopRecover

/-! # The constant group action on inverse polynomials preserves both weight boxes -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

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

end ABCHeight.WittArc.TopTerm
