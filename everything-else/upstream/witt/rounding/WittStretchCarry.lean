import WittStretchLayer

/-!
# Degree control on Witt carries

In coordinate j a product of normalized units equals the sum of the two jth coordinates and the
jth coordinate of the product of their truncations below j. Bound the latter
by the degree of the universal multiplication polynomial.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector Polynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {j N : ℕ}

def universalMul (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] (j : ℕ) : MP k :=
  ((WittVector.mk p (fun i => MvPolynomial.X (2*i)) : WittVector p (MP k)) *
    WittVector.mk p (fun i => MvPolynomial.X (2*i+1))).coeff j

omit [CharP k p] in
lemma multiply_degree (U V : WittVector p (Polynomial k)) (j : ℕ)
    (b : ℕ) (hu : ∀ i, (U.coeff i).natDegree ≤ b)
    (hv : ∀ i, (V.coeff i).natDegree ≤ b) :
    ((U*V).coeff j).natDegree ≤ b*(universalMul p k j).totalDegree := by
  let f (i : ℕ) := if i%2 = 0 then U.coeff (i/2) else V.coeff (i/2)
  let A := (WittVector.mk p (fun i => MvPolynomial.X (2*i)) : WittVector p (MP k))
  let D := (WittVector.mk p (fun i => MvPolynomial.X (2*i+1)) : WittVector p (MP k))
  have ha : WittVector.map (MvPolynomial.eval₂Hom C f) A = U := by
    ext1 i
    change MvPolynomial.eval₂Hom C f (MvPolynomial.X (2*i)) = _
    rw [MvPolynomial.eval₂Hom_X']
    simp [f]
  have hd : WittVector.map (MvPolynomial.eval₂Hom C f) D = V := by
    ext1 i
    change MvPolynomial.eval₂Hom C f (MvPolynomial.X (2*i+1)) = _
    rw [MvPolynomial.eval₂Hom_X']
    have h1 : (2*i+1)%2 ≠ 0 := by omega
    have h2 : (2*i+1)/2=i := by omega
    rw [show f (2*i+1) = _ from ite_eq_right h1,h2]
  have hf : ∀ i, (f i).natDegree ≤ b := by
    intro i
    unfold f
    split
    · exact hu _
    · exact hv _
  have hs := arc_subst_degree (universalMul p k j) f hf
  unfold universalMul at hs
  rw [← WittVector.map_coeff,map_mul,ha,hd] at hs
  exact hs

lemma product_diff {t : ℕ} (U U' V : WittVector p (Polynomial k))
    (h : ∀ i < t, U.coeff i = U'.coeff i) (hv : V.coeff 0 = 1) :
    (U*V).coeff t - (U'*V).coeff t = U.coeff t - U'.coeff t := by
  have hw := sub_low_zero U U' t h
  have he : ∀ i < t, (U*V).coeff i = (U'*V).coeff i := by
    apply low_eq_of_sub_zero
    rw [← sub_mul]
    intro i hi
    rw [mul_lead_coeff _ _ _ (fun j hj => hw j (lt_trans hj hi)) hv,hw i hi]
  rw [← sub_coeff_eq _ _ _ he,← sub_mul,mul_lead_coeff _ _ _ hw hv,sub_coeff_eq _ _ _ h]

lemma product_init (U V : WittVector p (Polynomial k)) (j : ℕ)
    (hj : 0 < j) (hu : U.coeff 0 = 1) (hv : V.coeff 0 = 1) :
    (U*V).coeff j = U.coeff j + V.coeff j +
      (WittVector.init j U * WittVector.init j V).coeff j := by
  have hi (W : WittVector p (Polynomial k)) : ∀ i < j,
      W.coeff i = (WittVector.init j W).coeff i := by
    intro i hi
    simp [WittVector.init,WittVector.select,hi]
  have hz (W : WittVector p (Polynomial k)) : (WittVector.init j W).coeff j = 0 := by
    simp [WittVector.init,WittVector.select]
  have h1 := product_diff U _ V (hi U) hv
  have h2 := product_diff V _ (WittVector.init j U) (hi V) ((hi U 0 hj).symm.trans hu)
  rw [hz,sub_zero] at h1
  rw [mul_comm V,mul_comm (WittVector.init j V),hz,sub_zero] at h2
  rw [sub_eq_iff_eq_add.mp h1,sub_eq_iff_eq_add.mp h2,add_assoc]

omit [CharP k p] in
lemma multiply_top_lower (U V : WittVector p (Polynomial k))
    (hN : (universalMul p k (j+1)).totalDegree < N)
    (hu : ∀ i ≤ j, (U.coeff i).natDegree ≤ p^2*tailPower N i)
    (hv : ∀ i ≤ j, (V.coeff i).natDegree ≤ p^2*tailPower N i) :
    ((WittVector.init (j+1) U * WittVector.init (j+1) V).coeff (j+1)).natDegree <
      p^2*tailPower N (j+1) := by
  have hn : 0 < N := by omega
  have hd (W : WittVector p (Polynomial k))
      (hW : ∀ i ≤ j, (W.coeff i).natDegree ≤ p^2*tailPower N i) :
      ∀ i, ((WittVector.init (j+1) W).coeff i).natDegree ≤ p^2*N^j := by
    intro i
    simp only [WittVector.init,WittVector.select,WittVector.coeff_mk]
    split
    · next hi =>
      apply (hW i (Nat.le_of_lt_succ hi)).trans
      apply Nat.mul_le_mul_left
      unfold tailPower
      split
      · exact Nat.zero_le _
      · exact Nat.pow_le_pow_right hn (Nat.le_of_lt_succ hi)
    · simp
  have hp := (Fact.out : p.Prime).pos
  have H := Nat.mul_lt_mul_of_pos_left hN (Nat.mul_pos (pow_pos hp 2) (pow_pos hn j))
  rw [mul_assoc _ _ N,← pow_succ] at H
  simpa only [tailPower,Nat.succ_ne_zero,ite_false] using
    (multiply_degree _ _ (j+1) _ (hd U hu) (hd V hv)).trans_lt H

lemma multiply_top (U V : WittVector p (Polynomial k)) (a b : k)
    (hu₀ : U.coeff 0 = 1) (hv₀ : V.coeff 0 = 1)
    (hN : (universalMul p k (j+1)).totalDegree < N)
    (hu : ∀ i ≤ j, (U.coeff i).natDegree ≤ p^2*tailPower N i)
    (hv : ∀ i ≤ j, (V.coeff i).natDegree ≤ p^2*tailPower N i)
    (hu' : TopAt (U.coeff (j+1)) (p^2*tailPower N (j+1)) a)
    (hv' : TopAt (V.coeff (j+1)) (p^2*tailPower N (j+1)) b) :
    TopAt ((U*V).coeff (j+1)) (p^2*tailPower N (j+1)) (a+b) := by
  have hl := multiply_top_lower U V hN hu hv
  rw [product_init _ _ _ (Nat.succ_pos _) hu₀ hv₀]
  refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hu'.1 hv'.1)
    hl.le,?_⟩
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt hl,add_zero,coeff_add,hu'.2,hv'.2]

end ABCHeight.WittArc
