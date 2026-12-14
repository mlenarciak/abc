import WittSpineFour

/-! # Recovering the bounded opposite polynomial after division by the residue -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial WittVector Mesh
variable {k : Type*} [Field k] {p b h r n m : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k] {P Q R : MP k}

omit [Infinite k] in
lemma B_onto (Z : WittVector p k) (hz : Z.coeff 0 = 1) :
    ∃ W, Z = B W := by
  let U := WittVector.mkUnit (a := 1) (A := Z) hz
  let V : WittVector p k := ↑U⁻¹
  have he : Z * V = 1 := Units.mul_inv U
  have h0 := congrArg (constantCoeff : WittVector p k →+* k) he
  rw [map_mul,map_one] at h0
  change Z.coeff 0 * V.coeff 0 = 1 at h0
  rw [hz,one_mul] at h0
  have h1 : (1 - V).coeff 0 = 0 := by
    change (constantCoeff : WittVector p k →+* k) (1 - V) = 0
    rw [map_sub,map_one]
    exact sub_eq_zero.mpr h0.symm
  refine ⟨drop (1-V), B_unique _ _ ?_⟩
  rw [V_drop _ h1,sub_sub_cancel,he]

omit [Infinite k] in
lemma B_scale (Z : WittVector p k) (hz : Z.coeff 0 ≠ 0) :
    ∃ (W : WittVector p k) (x : k), Z = teichmuller p x * (-B W) := by
  let x := -Z.coeff 0
  have hx : x ≠ 0 := neg_ne_zero.mpr hz
  have he : (teichmuller p x⁻¹ * (-Z)).coeff 0 = 1 := by
    rw [scale_coeff,pow_zero,pow_one,
      show (-Z).coeff 0 = -Z.coeff 0 from map_neg (constantCoeff : WittVector p k →+* k) Z]
    exact inv_mul_cancel₀ hx
  obtain ⟨W,hW⟩ := B_onto _ he
  refine ⟨W,x,?_⟩
  rw [← hW,mul_neg _ Z,neg_neg,← mul_assoc,← map_mul,mul_inv_cancel₀ hx,map_one,one_mul]

lemma recover (hQ : ∀ e ∈ Q.support, Fits (h+1) e) :
    ∃ R : MP k, (∀ e ∈ R.support, Fits (h+1) e) ∧ OnInverse p Q R := by
  let F : ℕ → MP k := fun j => inverseTerm p j 1
  refine ⟨trim (h+1) (eval₂Hom C F Q), fun _ he => mem_trim _ _ he,?_⟩
  intro Z T he
  rw [eval_trim,eval_comp]
  apply eval_same hQ
  intro j hj
  let f : ℕ → k := fun i => if i < h+1 then T.coeff i else 0
  have hv : eval f (F j) = eval T.coeff (F j) := by
    apply eval_same (h := j+1) (fun _ hw => inverseTerm_fits j 1 hw)
    intro l hl
    exact ite_eq_left (by omega)
  change Z.coeff j = eval f (F j)
  rw [hv,inverseTerm_eval,pow_one]
  exact (inverseSum_coeff Z T he j).symm

lemma opposite_box (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hm : Opposite p (weights p Q) (chart p h Q) m) :
    ∃ R : MP k, Box (h+1) p m R ∧ OnInverse p Q R := by
  obtain ⟨R,hR,he⟩ := recover (p := p) hQ
  refine ⟨R,?_,he⟩
  intro e he'
  refine ⟨hR _ he',?_⟩
  by_contra! hle
  let i := wt p e
  have hzero (W : WittVector p k) : eval (-B W).coeff (layer p R i) = 0 := by
    obtain ⟨L,hL,hval⟩ := hm W
    have hu : scalarSeries p R (-B W).coeff = L := by
      apply Polynomial.funext
      intro x
      rw [hval,scalarSeries_eval,mul_neg,← he _ _ (reciprocal x W),expand_scale]
      exact Finset.sum_congr rfl fun j _ => by rw [chart_eval hQ]
    rw [← scalarSeries_coeff,hu]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hL.trans_lt hle)
  have ht : X 0 * layer p R i = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul,eval_X,map_zero]
    by_cases hz : v 0 = 0
    · rw [hz,zero_mul]
    obtain ⟨W,x,hw⟩ := B_scale (WittVector.mk p v) hz
    change v 0 * eval (WittVector.mk p v).coeff (layer p R i) = 0
    rw [hw,layer_scale,hzero,mul_zero,mul_zero]
  have hw := (mem_layer p R i e).mpr ⟨he',rfl⟩
  rw [(mul_eq_zero.mp ht).resolve_left (X_ne_zero _),support_zero] at hw
  exact Finset.notMem_empty _ hw

end ABCHeight.WittArc.TopTerm
