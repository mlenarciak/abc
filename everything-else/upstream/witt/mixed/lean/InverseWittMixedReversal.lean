import InverseWittMixedBound

/-! # Cancellation of the opposite highest coefficient -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset Polynomial WittVector Mesh
variable {k : Type*} [Field k] {p L j n : ℕ} {a b d : Exp} {Q R : MP k}
    [Fact p.Prime] [CharP k p]

lemma p_power_coeff (h : ℕ) (Z : WittVector p k) :
    ((p : WittVector p k)^h * Z).coeff h = (Z.coeff 0)^(p^h) := by
  induction h with
  | zero => rw [pow_zero,one_mul,pow_zero,pow_one]
  | succ h ih =>
    rw [pow_succ,mul_right_comm,← frobenius_verschiebung,coeff_frobenius_charP,
      verschiebung_coeff_succ,ih,← pow_mul,pow_succ]

lemma reverse_zero (j : ℕ) (Z : WittVector p k) :
    (reverseSum j 0 Z).coeff j = (-Z.coeff 0)^((j+1)*p^j) := by
  rw [reverseSum,sum_range_succ]
  have hs : ∑ i ∈ range j, teichmuller p ((0:k)^(j-i)) *
      ((p : WittVector p k)^i * (-Z)^(i+1)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne',teichmuller_zero,zero_mul]
  rw [hs,zero_add,Nat.sub_self,pow_zero,map_one,one_mul,p_power_coeff,pow_mul]
  have he : ((-Z)^(j+1)).coeff 0 = (-Z.coeff 0)^(j+1) := by
    change (WittVector.constantCoeff : WittVector p k →+* k) ((-Z)^(j+1)) = _
    rw [map_pow,map_neg]
    rfl
  rw [he]

/-- At every weighted point, keep the exact constant term of the reversed polynomial. -/
def Reverses (p n : ℕ) (R : MP k) : Prop :=
  ∀ v : ℕ → k, ∃ P : Polynomial k, P.eval 0 = (-v 0)^n ∧
    ∀ t : k, t ≠ 0 → P.eval t = t^n * MvPolynomial.eval (fun i => t⁻¹^(p^i)*v i) R

lemma reverse_slot (j r : ℕ) :
    Reverses p ((j+1)*(p^j*r)) (inverseTerm p j r : MP k) := by
  intro v
  let Z := WittVector.mk p v
  let Y := reverseSum j X (WittVector.map (C : k →+* k[X]) Z)
  have he (t : k) : (Y.coeff j ^ r).eval t = (reverseSum j t Z).coeff j ^ r := by
    change evalRingHom t _ = _
    rw [map_pow,← WittVector.map_coeff]
    have hw : WittVector.map (evalRingHom t) (WittVector.map (C : k →+* k[X]) Z) = Z := by
      ext i
      rw [WittVector.map_coeff,WittVector.map_coeff]
      exact eval_C
    have hh : WittVector.map (evalRingHom t) Y = reverseSum j t Z := by
      unfold Y
      simp only [reverseSum,map_sum,map_mul,map_teichmuller,map_pow,map_neg,map_natCast,
        hw,coe_evalRingHom,eval_X]
    rw [hh]
  refine ⟨Y.coeff j^r,?_,?_⟩
  · rw [he,reverse_zero,← pow_mul,mul_assoc]
    rfl
  intro t ht
  have hw' : WittVector.mk p (fun i => t⁻¹ ^ p ^ i * v i) = teichmuller p t⁻¹ * Z := by
    ext i
    exact (scale_coeff t⁻¹ Z i).symm
  rw [he,inverseTerm_eval,hw',reverseSum_eq j ht,scale_coeff,mul_pow,← pow_mul,← pow_mul]

omit [Fact p.Prime] [CharP k p] in
lemma Reverses.mul {m : ℕ} (H : Reverses p n Q) (G : Reverses p m R) :
    Reverses p (n+m) (Q*R) := by
  intro v
  obtain ⟨P,hP,hP'⟩ := H v
  obtain ⟨S,hS,hS'⟩ := G v
  refine ⟨P*S,by rw [eval_mul,hP,hS,pow_add],?_⟩
  intro t ht
  rw [eval_mul,hP' t ht,hS' t ht,map_mul,pow_add]
  ring

variable [Infinite k]

lemma opposite_monomial (p : ℕ) [Fact p.Prime] [CharP k p] (hf : Fits L d) :
    ∃ R : MP k, Box L p (energy p d) R ∧
      OnInverse p (MvPolynomial.monomial d 1) R ∧ Reverses p (energy p d) R := by
  induction d using Finsupp.induction with
  | zero =>
    have he : energy p 0 = 0 := by simp [energy]
    rw [he,MvPolynomial.monomial_zero',map_one]
    exact ⟨1,Box.one p,fun _ _ _ => by simp,fun _ => ⟨1,by simp,fun _ _ => by simp⟩⟩
  | single_add j r d _ hr ih =>
    have hj : j < L :=
      hf j (by rw [Finsupp.support_add_eq_union,mem_union]; exact Or.inl (by simp [hr]))
    have hd : Fits L d :=
      fun i hi => hf i (by rw [Finsupp.support_add_eq_union,mem_union]; exact Or.inr hi)
    obtain ⟨R,H,G,A⟩ := ih hd
    have hB : Box L p ((j+1)*(p^j*r)) (inverseTerm p j r : MP k) := by
      intro e he
      refine ⟨fun i hi => (inverseTerm_fits j r he _ hi).trans_le hj,?_⟩
      rw [← mul_assoc]
      exact inverseTerm_weight j r _ he
    rw [energy_add,energy_single,MvPolynomial.monomial_single_add]
    refine ⟨_,hB.mul H,?_,(reverse_slot j r).mul A⟩
    intro Z T ht
    rw [map_mul,map_mul,G Z T ht,(inverseTerm_presents j r).onInverse Z T ht]

omit [Fact p.Prime] [CharP k p] in
lemma Reverses.drop (H : Reverses p n Q) (G : Reverses p n R) (hn : 0 < n) :
    ∀ e ∈ (Q-R).support, wt p e ≤ n-1 := by
  apply degree_by_reversal
  intro v
  obtain ⟨P,hP,hP'⟩ := H v
  obtain ⟨S,hS,hS'⟩ := G v
  have hd : X ∣ P-S := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,hP,hS,sub_self]
  obtain ⟨A,hA⟩ := hd
  refine ⟨A,?_⟩
  intro t ht
  apply mul_left_cancel₀ ht
  have hx := congrArg (Polynomial.eval t) hA
  rw [eval_sub,hP' t ht,hS' t ht,eval_mul,eval_X,← mul_sub] at hx
  rw [← hx,map_sub,← mul_assoc,← pow_succ',show n-1+1 = n by omega]

end ABCHeight.InverseWitt.Mixed
