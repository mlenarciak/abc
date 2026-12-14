import WittArcDiff

/-!
# Multiplying out the first two Witt positions

Write Z=X+pZX and use their common coordinate D. At the second step
a carry J appears. Remaining products are kept inside Verschiebung.
-/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector
variable {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {Z X A C : WittVector p k} {D z : k}

lemma shifted_zero (H : Z = X+(p : WittVector p k)*Z*X) :
    Z.coeff 0 = X.coeff 0 := by
  have he := congrArg (WittVector.constantCoeff : WittVector p k →+* k) H
  rw [map_add,map_mul,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,zero_mul,add_zero] at he
  exact he

lemma common_product (D : k) (A C : WittVector p k) :
    (teichmuller p D + verschiebung A)*(teichmuller p D + verschiebung C) =
      teichmuller p (D^2) + verschiebung (teichmuller p (D^p)*(A+C)+(p : WittVector p k)*A*C) := by
  have hu : verschiebung ((p : WittVector p k)*A*C)=verschiebung A*verschiebung C := by
    rw [← verschiebung_mul_frobenius,frobenius_verschiebung]
    congr 1
    ring
  rw [map_add,hu,mul_add _ A C,map_add,← teich_mul_V,← teich_mul_V,map_pow]
  ring

lemma shifted_tail (H : Z = X+(p : WittVector p k)*Z*X)
    (hZ : Z.coeff 0 = D) (hX : X.coeff 0 = D) :
    drop Z = drop X + teichmuller p ((D^p)^2) + verschiebung
      (WittVector.frobenius (teichmuller p (D^p)*(drop Z+drop X)+(p : WittVector p k)*drop Z*drop X)) := by
  have hz : teichmuller p D+verschiebung (drop Z) = Z := by
    simpa only [hZ] using split_W Z
  have hx : teichmuller p D+verschiebung (drop X) = X := by
    simpa only [hX] using split_W X
  have ha := common_product D (drop Z) (drop X)
  rw [hz,hx] at ha
  have he : drop Z = drop X + WittVector.frobenius (Z*X) := by
    apply verschiebung_injective p k
    rw [map_add,verschiebung_frobenius]
    apply add_left_cancel (a := teichmuller p D)
    rw [hz,← add_assoc,hx]
    linear_combination H
  rw [ha,map_add,F_teich,frobenius_verschiebung,← verschiebung_frobenius,← add_assoc,
    ← pow_mul,mul_comm 2 p,pow_mul] at he
  exact he

lemma shifted_one (H : Z = X+(p : WittVector p k)*Z*X) :
    Z.coeff 1 = X.coeff 1 + (X.coeff 0 ^ p)^2 := by
  have ht := congrArg (fun U : WittVector p k => U.coeff 0)
    (shifted_tail H (shifted_zero H) rfl)
  rw [add_coeff_zero,add_coeff_zero,teichmuller_coeff_zero,verschiebung_coeff_zero,add_zero] at ht
  exact ht

def carry (p : ℕ) [Fact p.Prime] (z U V : k) : WittVector p k :=
  drop (teichmuller p V+teichmuller p (z^2)-teichmuller p U)

omit [CharP k p] in
lemma carry_identity (U V z : k) (hu : U=V+z^2) :
    verschiebung (carry p z U V) = teichmuller p V+teichmuller p (z^2)-teichmuller p U := by
  refine V_drop _ ?_
  have h := map_sub (WittVector.constantCoeff : WittVector p k →+* k)
    (teichmuller p V + teichmuller p (z^2)) (teichmuller p U)
  rw [show (WittVector.constantCoeff : WittVector p k →+* k) _ =
    (teichmuller p V+teichmuller p (z^2)-teichmuller p U).coeff 0 from rfl] at h
  rw [h,map_add,hu]
  exact sub_self _

end ABCHeight.WittArc.Pent
