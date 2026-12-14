import WittMeshIff

/-!
# Scalar separations with charges inherited from another term

A polynomial must be zero when its inherited charge exceeds its
allowance. This convention permits multiplication without dividing
into cases when a branch has already spent its budget.
-/

noncomputable section
namespace ABCHeight.WittArc.Spine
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

end ABCHeight.WittArc.Spine
