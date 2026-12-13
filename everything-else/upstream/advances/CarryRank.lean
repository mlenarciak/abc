import CarryResidual

/-!
The residual multiplication blocks define linear endomorphisms on the
polynomials of degree less than p. Their commutator is skew-adjoint for
a nondegenerate pairing, so its rank is at most p-1. The preceding
file gives the matching lower bound.
-/

namespace ABCHeight.Cauchy.Residual

open Polynomial

variable {K : Type*} [Field K]

lemma degree_sub {p : ℕ} (hp : 0 < p) (h : degreeLT K p) :
    (h : K[X]).natDegree < p := by
  by_cases hn : (h : K[X]) = 0
  · simpa [hn]
  · exact (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp h.property)

lemma act_bound {p : ℕ} (hp : 0 < p) (z : K) (f h : K[X]) (hf : f.natDegree < p)
    (hh : h.natDegree < p) : (act p z f h).natDegree < p := by
  apply (natDegree_add_le _ _).trans_lt
  exact max_lt (low_bound hp f h) ((natDegree_smul_le _ _).trans_lt (high_bound f h hf hh))

noncomputable def actMap (p : ℕ) (hp : 0 < p) (z : K) (f : K[X]) (hf : f.natDegree < p) :
    Module.End K (degreeLT K p) where
  toFun h := ⟨act p z f h, by
    rw [mem_degreeLT]
    exact (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
      (act_bound hp z f h hf (degree_sub hp h))))⟩
  map_add' u v := by
    apply Subtype.ext
    change act p z f ((u:K[X])+v) = act p z f u + act p z f v
    unfold act low high
    rw [mul_add,add_modByMonic,add_divByMonic,smul_add]
    abel
  map_smul' c h := by
    apply Subtype.ext
    change act p z f (c • (h:K[X])) = c • act p z f h
    unfold act low high
    rw [mul_smul_comm,smul_modByMonic,smul_divByMonic,smul_add,smul_comm c z]

lemma act_coeff {p : ℕ} (hp : 0 < p) (z : K) (f h r : K[X]) (hr : r.natDegree < p) :
    (act p z f h * r).coeff (p-1) =
      (f*h*r).coeff (p-1) + z * (f*h*r).coeff (2*p-1) := by
  have he : f*h*r = low p f h * r + X^p*(high p f h*r) := by
    rw [← split p f h,add_mul,mul_assoc]
  have hl : (low p f h*r).coeff (2*p-1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    have := low_bound hp f h
    omega
  unfold act
  simp only [add_mul,smul_mul_assoc,coeff_add,coeff_smul,smul_eq_mul,he,hl,coeff_X_pow_mul']
  rw [ite_eq_right (by omega : ¬ p ≤ p-1),ite_eq_left (by omega : p ≤ 2*p-1),
    show 2*p-1-p=p-1 by omega,add_zero,zero_add]

lemma act_selfadjoint {p : ℕ} (hp : 0 < p) (z : K) (f h r : K[X])
    (hh : h.natDegree < p) (hr : r.natDegree < p) :
    (act p z f h * r).coeff (p-1) = (h * act p z f r).coeff (p-1) := by
  rw [mul_comm h,act_coeff hp z f h r hr,act_coeff hp z f r h hh,
    mul_right_comm f r h]



noncomputable def pairAct (p : ℕ) (hp : 0 < p) (a b z w u v : K) :
    Module.End K (degreeLT K p) :=
  let A := actMap p hp z (carry p a u) (carry_bound p hp a u)
  let B := actMap p hp w (carry p b v) (carry_bound p hp b v)
  A.comp B - B.comp A

lemma pairAct_val {p : ℕ} (hp : 0 < p) (a b z w u v : K) (h : degreeLT K p) :
    (pairAct p hp a b z w u v h : K[X]) =
      act p z (carry p a u) (act p w (carry p b v) h) -
      act p w (carry p b v) (act p z (carry p a u) h) := rfl

lemma pairAct_skew {p : ℕ} (hp : 0 < p) (a b z w u v : K) (h r : degreeLT K p) :
    (((pairAct p hp a b z w u v h : K[X])*r).coeff (p-1)) =
      -(((pairAct p hp a b z w u v r : K[X])*h).coeff (p-1)) := by
  let f := carry p a u
  let g := carry p b v
  have hf := carry_bound p hp a u
  have hg := carry_bound p hp b v
  have hh := degree_sub hp h
  have hr := degree_sub hp r
  simp only [pairAct_val,sub_mul,coeff_sub]
  rw [act_selfadjoint hp z f _ _ (act_bound hp w g _ hg hh) hr,
      act_selfadjoint hp w g _ _ (act_bound hp z f _ hf hh) hr,
      act_selfadjoint hp z f _ _ (act_bound hp w g _ hg hr) hh,
      act_selfadjoint hp w g _ _ (act_bound hp z f _ hf hr) hh]
  rw [mul_comm (act p w g h),mul_comm (act p z f h)]
  ring

lemma reversed_coeff {p : ℕ} (f : K[X]) (i : Fin p) :
    (f * X^(Fin.revPerm i : ℕ)).coeff (p-1) = f.coeff i := by
  have hi : (Fin.revPerm i : ℕ) = p-1-i := by
    change p-((i:ℕ)+1) = p-1-i
    omega
  rw [hi,coeff_mul_X_pow',ite_eq_left (by omega : p-1-i ≤ p-1),
    show p-1-(p-1-i)=(i:ℕ) by omega]

lemma pairAct_det {p : ℕ} (hp : 0 < p) (ho : Odd p) (hn : (2:K) ≠ 0)
    (a b z w u v : K) : LinearMap.det (pairAct p hp a b z w u v) = 0 := by
  let e := degreeLT.basis K p
  let L := pairAct p hp a b z w u v
  let M := LinearMap.toMatrix e e L
  have hm : M = -(M.transpose.submatrix Fin.revPerm Fin.revPerm) := by
    ext i j
    have hu := pairAct_skew hp a b z w u v (e j) (e (Fin.revPerm i))
    have hj : (X^(j:ℕ) : K[X]) = X^(Fin.revPerm (Fin.revPerm j):ℕ) := by
      simp
    rw [show (e (Fin.revPerm i) : K[X]) = X^(Fin.revPerm i:ℕ) from degreeLT.basis_val _,
      reversed_coeff,show (e j : K[X]) = X^(j:ℕ) from degreeLT.basis_val _,hj,
      reversed_coeff] at hu
    simp only [M,Matrix.neg_apply,Matrix.submatrix_apply,Matrix.transpose_apply,
      LinearMap.toMatrix_apply]
    exact hu
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_neg,Matrix.det_submatrix_equiv_self,Matrix.det_transpose,
      Fintype.card_fin,ho.neg_one_pow,neg_one_mul] at hd
  have hz : (2:K)*M.det = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hd
  have hh := (mul_eq_zero.mp hz).resolve_left hn
  change M.det = 0 at hh
  unfold M at hh
  rw [LinearMap.det_toMatrix] at hh
  exact hh


/-- The actual two carry actions have a commutator with one-dimensional
kernel and rank exactly p-1 for distinct residual parameters. -/
theorem comm_rank {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a b z w : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hzw : w ≠ z) (u v : ZMod p) :
    let L := pairAct p (by omega) a b z w u v
    Module.finrank (ZMod p) (LinearMap.ker L) = 1 ∧
      Module.finrank (ZMod p) (LinearMap.range L) = p-1 := by
  intro L
  have hp0 : 0 < p := by omega
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hn : (2:ZMod p) ≠ 0 := by
    intro he
    have hc : ((2:ℕ) : ZMod p) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((CharP.cast_eq_zero_iff (ZMod p) p _).mp hc)
    omega
  have hz : LinearMap.det L = 0 := pairAct_det hp0 ho hn _ _ _ _ _ _
  have hpos : Module.finrank (ZMod p) (LinearMap.ker L) ≠ 0 :=
    fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (Submodule.finrank_eq_zero.mp h)
  let T : (LinearMap.ker L) →ₗ[ZMod p] ZMod p :=
    { toFun := fun h => (h.val.val).coeff (p-1)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  have ht : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro h hh
    change h.val.val.coeff (p-1) = 0 at hh
    have hd := degree_sub hp0 h.val
    have he := LinearMap.mem_ker.mp h.property
    have hc := congrArg Subtype.val he
    change (pairAct p hp0 a b z w u v h.val).val = 0 at hc
    rw [pairAct_val,sub_eq_zero] at hc
    apply Subtype.ext
    apply Subtype.ext
    change h.val.val = 0
    by_contra hne
    have hd' : h.val.val.natDegree < p-1 := by
      by_contra hnd
      rw [show p-1=h.val.val.natDegree by omega,coeff_natDegree] at hh
      exact (leadingCoeff_ne_zero.mpr hne) hh
    exact hne (comm_kernel hp ha hb hzw u v h.val.val hd' hc)
  have hdim := LinearMap.finrank_le_finrank_of_injective ht
  rw [Module.finrank_self] at hdim
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [(degreeLTEquiv (ZMod p) p).finrank_eq,Module.finrank_pi,Fintype.card_fin] at hsum
  omega

end ABCHeight.Cauchy.Residual

#print axioms ABCHeight.Cauchy.Residual.comm_rank
