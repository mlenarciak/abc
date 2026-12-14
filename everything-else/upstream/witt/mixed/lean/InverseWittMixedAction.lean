import InverseWittMixedDigits

/-! # The rightmost coefficient of the principal-unit action -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset MvPolynomial TopTerm Mesh
variable {k : Type*} [Field k] {p L j : ℕ} {a b d : Exp} {P Q : MP k}

lemma Bound.coeff_mul (H : Bound a P) (G : Bound b Q) :
    (P*Q).coeff (a+b) = P.coeff a * Q.coeff b := by
  rw [MvPolynomial.coeff_mul,sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)]
  · rintro ⟨x,y⟩ hxy hne
    have hh : x+y=a+b := mem_antidiagonal.mp hxy
    by_contra hn
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
    have ha := H x (mem_support_iff.mpr hx)
    have hb := G y (mem_support_iff.mpr hy)
    have he : x=a := by
      by_contra hxa
      have hlt : toColex (x+y) < toColex (a+b) :=
        add_lt_add_of_lt_of_le (lt_of_le_of_ne ha (toColex.injective.ne hxa)) hb
      exact hlt.ne (congrArg toColex hh)
    subst x
    exact hne (Prod.ext rfl (add_left_cancel hh))

lemma Bound.coeff_pow (H : Bound (Finsupp.single j 1) P)
    (Hc : P.coeff (Finsupp.single j 1) = 1) (r : ℕ) :
    (P^r).coeff (Finsupp.single j r) = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Finsupp.single_add,(H.power r).coeff_mul H,ih,Hc,one_mul]

lemma mono_box (p : ℕ) (H : Fits L d) (c : k) :
    Box L p (wt p d) (monomial d c) := by
  intro t ht
  rw [mem_singleton.mp (support_monomial_subset ht)]
  exact ⟨H,le_rfl⟩

variable [Fact p.Prime] [Infinite k] [CharP k p]

lemma act_var (D : WittVector p k) (hj : j < L) :
    act L D (X j) = X j + trim j (act L D (X j)) := by
  have hf := Box.var (k:=k) p hj
  apply MvPolynomial.funext
  intro v
  let W := WittVector.mk p v
  let V := WittVector.mk p fun i => if i < j then v i else 0
  rw [map_add,eval_X,eval_trim]
  change eval W.coeff _ = _ + eval V.coeff _
  rw [act_eval hf,act_eval hf,eval_X,eval_X]
  have ha := move_diff D W V j (fun i hi => (ite_eq_left hi).symm)
  have hz : V.coeff j = 0 := ite_eq_right (lt_irrefl _)
  rw [hz,sub_zero] at ha
  exact sub_eq_iff_eq_add.mp ha

lemma bound_act_var (D : WittVector p k) (hj : j < L) :
    Bound (Finsupp.single j 1) (act L D (X j)) := by
  rw [act_var D hj]
  exact (Bound.var j).add (Bound.lower j fun _ he => mem_trim _ _ he)

lemma coeff_act_var (D : WittVector p k) (hj : j < L) :
    (act L D (X j)).coeff (Finsupp.single j 1) = 1 := by
  have hh : Finsupp.single j 1 ∉ (trim j (act L D (X j))).support := by
    intro ht
    have he := fits_zero (mem_trim _ _ ht) (le_refl j)
    simp at he
  rw [act_var D hj,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,notMem_support_iff.mp hh,add_zero,X,coeff_monomial,ite_eq_left rfl]

lemma Bound.action (H : Bound a P) (hf : ∀ d ∈ P.support, Fits L d)
    (D : WittVector p k) : Bound a (act L D P) :=
  H.substitute hf _ (eval₂Hom_C _ _) (fun _ hj => bound_act_var D hj)

lemma bound_act_mono (D : WittVector p k) (hf : Fits L d) (c : k) :
    Bound d (act L D (monomial d c)) := by
  refine Bound.action ?_ (fun _ he => (mono_box p hf c _ he).1) D
  intro e he
  rw [mem_singleton.mp (support_monomial_subset he)]

lemma coeff_act_mono (D : WittVector p k) (hf : Fits L d) (c : k) :
    (act L D (monomial d c)).coeff d = c := by
  induction d using Finsupp.induction with
  | zero =>
    rw [monomial_zero',act,eval₂Hom_C,coeff_zero_C]
  | single_add j r d _ hr ih =>
    have hj : j < L :=
      hf j (by rw [Finsupp.support_add_eq_union,mem_union]; exact Or.inl (by simp [hr]))
    have hd : Fits L d :=
      fun i hi => hf i (by rw [Finsupp.support_add_eq_union,mem_union]; exact Or.inr hi)
    have h := bound_act_var D hj
    rw [monomial_single_add,act,map_mul,map_pow]
    change ((act L D (X j))^r * act L D (monomial d c)).coeff _ = _
    rw [(h.power r).coeff_mul (bound_act_mono D hd c),h.coeff_pow (coeff_act_var D hj),ih hd,one_mul]

omit [Infinite k] [CharP k p] in
lemma coeff_act_zero (D : WittVector p k) (hf : Fits L d) (c : k) :
    (act L D (monomial d c)).coeff 0 = eval D.coeff (monomial d c) := by
  have hv := act_eval (mono_box p hf c) D 0
  rw [show (0 : WittVector p k).coeff = fun _ => 0 by ext; simp,eval_zero',
    constantCoeff_eq,move,zero_add,mul_zero,zero_mul,add_zero] at hv
  exact hv

end ABCHeight.InverseWitt.Mixed
