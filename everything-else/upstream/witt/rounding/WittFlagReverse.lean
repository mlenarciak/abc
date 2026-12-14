import WittAttainment

/-!
# Leading opposite monomial of a single inverse coordinate

Ordinary coordinate j has weight p^j. Its inverse polynomial has
opposite weight at most (j+1)p^j and the leading reversed coefficient
is a pure power of the negative of coordinate zero.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector Polynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

def Reverses (p W : ℕ) (Q : MP k) : Prop :=
  ∀ v : ℕ → k, ∃ E : Polynomial k, E.eval 0 = (-v 0)^W ∧
    ∀ t : k, t ≠ 0 → E.eval t =
      t^W * MvPolynomial.eval (fun j => t⁻¹^(p^j)*v j) Q

theorem ppow_mul_top (h : ℕ) (Z : WittVector p k) :
    ((p : WittVector p k)^h * Z).coeff h = (Z.coeff 0)^(p^h) := by
  induction h with
  | zero => rw [pow_zero,one_mul,pow_zero,pow_one]
  | succ h ih =>
    rw [pow_succ',mul_assoc,mul_comm (p : WittVector p k),← verschiebung_frobenius,
      verschiebung_coeff_succ,coeff_frobenius_charP,ih,← pow_mul,pow_succ]

theorem reverseSum_top (h : ℕ) (Z : WittVector p k) :
    (reverseSum h 0 Z).coeff h = (-Z.coeff 0)^((h+1)*p^h) := by
  unfold reverseSum
  rw [Finset.sum_eq_single h]
  · rw [Nat.sub_self,pow_zero,map_one,one_mul,ppow_mul_top]
    have hc : ((-Z)^(h+1)).coeff 0 = (-Z.coeff 0)^(h+1) := by
      let c : WittVector p k →+* k := constantCoeff
      change c ((-Z)^(h+1)) = (-c Z)^(h+1)
      rw [map_pow,map_neg]
    rw [hc,pow_mul]
  · intro j hj ne
    rw [Finset.mem_range] at hj
    rw [zero_pow (show h-j ≠ 0 by omega),teichmuller_zero,zero_mul]
  · intro nh
    exact (nh (Finset.mem_range.mpr (Nat.lt_succ_self h))).elim

private theorem reverse_map {R S : Type*} [CommRing R] [CommRing S]
    (h : ℕ) (f : R →+* S) (t : R) (Z : WittVector p R) :
    WittVector.map f (reverseSum h t Z) = reverseSum h (f t) (WittVector.map f Z) := by
  simp only [reverseSum,map_sum,map_mul,map_teichmuller,map_pow,map_neg,map_natCast]

theorem inverseTerm_reverses (h r : ℕ) :
    Reverses p ((h+1)*p^h*r) (inverseTerm p h r : MP k) := by
  intro v
  let Z := WittVector.mk p v
  let Y := reverseSum h X (WittVector.map (C : k →+* k[X]) Z)
  have he (t : k) : eval t (Y.coeff h) = (reverseSum h t Z).coeff h := by
    have hw : WittVector.map (evalRingHom t) (WittVector.map (C : k →+* k[X]) Z) = Z := by
      ext j
      rw [WittVector.map_coeff,WittVector.map_coeff]
      exact eval_C
    change evalRingHom t _ = _
    rw [← WittVector.map_coeff]
    unfold Y
    rw [reverse_map,hw,show evalRingHom t X = t from eval_X]
  refine ⟨Y.coeff h ^ r, ?_, ?_⟩
  · rw [eval_pow,he,reverseSum_top,← pow_mul]
    rfl
  · intro t ht
    have hw' : WittVector.mk p (fun j => t⁻¹ ^ p ^ j * v j) = teichmuller p t⁻¹ * Z := by
      ext j
      exact (scale_coeff t⁻¹ Z j).symm
    rw [eval_pow,he,reverseSum_eq h ht,scale_coeff,mul_pow,← pow_mul,← pow_mul,
      inverseTerm_eval,hw',Nat.mul_assoc (h+1) (p^h)]

omit [Fact p.Prime] [CharP k p] in
lemma Reverses.mul {a b : ℕ} {P Q : MP k} (hP : Reverses p a P)
    (hQ : Reverses p b Q) : Reverses p (a+b) (P*Q) := by
  intro v
  obtain ⟨E,hE,he⟩ := hP v
  obtain ⟨F,hF,hf⟩ := hQ v
  refine ⟨E*F,by rw [eval_mul,hE,hF,pow_add],?_⟩
  intro t ht
  rw [eval_mul,he _ ht,hf _ ht,map_mul,pow_add]
  ring

omit [Fact p.Prime] [CharP k p] in
lemma Reverses.cancel [Infinite k] {W : ℕ} {P Q : MP k}
    (hP : Reverses p W P) (hQ : Reverses p W Q) (hW : 0 < W) :
    ∀ e ∈ (P-Q).support, wt p e ≤ W-1 := by
  apply degree_by_reversal
  intro v
  obtain ⟨E,hE,he⟩ := hP v
  obtain ⟨F,hF,hf⟩ := hQ v
  have hd : X ∣ E-F := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,hE,hF,sub_self]
  obtain ⟨G,hG⟩ := hd
  refine ⟨G,?_⟩
  intro t ht
  apply mul_left_cancel₀ ht
  rw [← show (E-F).eval t = t*G.eval t by rw [hG,eval_mul,eval_X],
    eval_sub,he _ ht,hf _ ht,← mul_sub,map_sub,← mul_assoc,← pow_succ',
    Nat.sub_add_cancel hW]

end ABCHeight.WittArc
