import WittPentLaw

/-! # The mixed product is the only term that needs interpolation -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector
variable {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {Z X A C : WittVector p k} {D z : k}

lemma shifted_frob (A C : WittVector p k) (z : k) :
    WittVector.frobenius (teichmuller p z*(A+C)+(p : WittVector p k)*A*C) =
      teichmuller p (z^p*A.coeff 0^p)+teichmuller p (z^p*C.coeff 0^p)+
        verschiebung (teichmuller p (z^(p^2))*WittVector.frobenius (drop A+drop C)+
          WittVector.frobenius (WittVector.frobenius (A*C))) := by
  have he (W : WittVector p k) : WittVector.frobenius W =
      teichmuller p (W.coeff 0^p)+verschiebung (WittVector.frobenius (drop W)) := by
    conv_lhs => rw [← split_W W,map_add,F_teich,frobenius_verschiebung,← verschiebung_frobenius]
  rw [map_add,map_mul,F_teich,map_add,he A,he C,
    map_mul,map_mul,map_natCast,map_add,map_add,verschiebung_frobenius (WittVector.frobenius (A*C)),
    sq p,pow_mul,← teich_mul_V,map_mul,map_mul]
  simp only [map_mul,map_add,verschiebung_frobenius]
  ring

lemma shifted_second (H : Z = X+(p : WittVector p k)*Z*X) (hz : z=X.coeff 0^p) :
    drop (drop Z) - teichmuller p (z^p * Z.coeff 1^p) =
      drop (drop X) + teichmuller p (z^p * X.coeff 1^p) +
        carry p z (Z.coeff 1) (X.coeff 1) +
        verschiebung (teichmuller p (z^(p^2))*WittVector.frobenius (drop (drop Z)+drop (drop X))+
          WittVector.frobenius (WittVector.frobenius (drop Z * drop X))) := by
  have he := shifted_tail H (shifted_zero H) rfl
  rw [← hz,shifted_frob] at he
  have hh (W : WittVector p k) :
      verschiebung (drop W) = W - teichmuller p (W.coeff 0) := by
    apply eq_sub_of_add_eq
    rw [add_comm,split_W]
  apply verschiebung_injective p k
  rw [map_sub,map_add,map_add,map_add,hh,hh,drop_coeff,drop_coeff,
    carry_identity _ _ _ (by rw [hz,shifted_one H])]
  simp only [map_add,drop_coeff] at he ⊢
  linear_combination he

omit [CharP k p] in
lemma add_v_one (A C : WittVector p k) :
    (A+verschiebung C).coeff 1 = A.coeff 1 + C.coeff 0 := by
  have he := add_coeff_diff (verschiebung C) 0 A 1 (by
    intro i hi
    rw [show i=0 by omega,verschiebung_coeff_zero,WittVector.zero_coeff])
  rw [zero_add,WittVector.zero_coeff,sub_zero,add_comm] at he
  exact sub_eq_iff_eq_add'.mp he

end ABCHeight.WittArc.Pent
