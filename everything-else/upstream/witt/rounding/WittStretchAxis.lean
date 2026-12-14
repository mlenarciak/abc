import WittStretchCarry

/-!
# The two powers on a multiplied arc

After the multiplication the coefficient at the largest separating degree
is (z^p+1)^T, where T is the weighted tail above position zero.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector Polynomial Filter

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {j h N : ℕ}

def stretchSize (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (h N : ℕ) : Prop :=
  ∀ j ∈ range h, (universalB p k j).totalDegree < N ∧ (universalMul p k j).totalDegree < N

lemma stretchSize_eventually (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (h : ℕ) :
    ∀ᶠ N in atTop, stretchSize k p h N := by
  unfold stretchSize
  exact (eventually_all_finset _).mpr fun _ _ =>
    (eventually_gt_atTop _).and (eventually_gt_atTop _)

def stretchAux (p N : ℕ) (k : Type*) [Field k] : WittVector p (Polynomial k) :=
  WittVector.mk p fun j => if j = 0 then 1 else X^(p*N^j)

def stretchPoly (p N : ℕ) [Fact p.Prime] [CharP k p] (z : k) : WittVector p (Polynomial k) :=
  WittVector.frobenius (B (arcAxis p N z)) * WittVector.frobenius (stretchAux p N k)

def stretchAuxAt (p N : ℕ) [Fact p.Prime] (r : k) : WittVector p k :=
  -drop (WittVector.map (evalRingHom r) (stretchAux p N k))

def stretchValue (p N : ℕ) [Fact p.Prime] [CharP k p] (z r : k) : WittVector p k :=
  WittVector.frobenius (B (WittVector.frobenius (teichmuller p z * flagAxis p N r)))

lemma stretchAuxAt_multiplier (r : k) : multiplier (stretchAuxAt p N r) =
    WittVector.map (evalRingHom r) (WittVector.frobenius (stretchAux p N k)) := by
  let U := WittVector.map (evalRingHom r) (stretchAux p N k)
  have hz : U.coeff 0 = 1 := by simp [U,stretchAux]
  have hs := split_W U
  rw [hz,map_one] at hs
  rw [multiplier,stretchAuxAt,map_neg,sub_neg_eq_add,F_map,hs]

lemma stretchPoly_eval (z r : k) (j : ℕ) :
    ((stretchPoly p N z).coeff j).eval r =
      (stretchValue p N z r * multiplier (stretchAuxAt p N r)).coeff j := by
  rw [stretchPoly,← coe_evalRingHom,← WittVector.map_coeff,map_mul,
    ← stretchAuxAt_multiplier,F_map,B_map,arcAxis,F_map,map_mul,map_teichmuller,
    coe_evalRingHom,eval_C]
  rfl

lemma stretchAux_top (j : ℕ) :
    TopAt ((WittVector.frobenius (stretchAux p N k)).coeff (j+1))
      (p^2*tailPower N (j+1)) 1 := by
  rw [coeff_frobenius_charP]
  simp only [stretchAux,WittVector.coeff_mk,tailPower,Nat.succ_ne_zero,ite_false]
  rw [← pow_mul,show p*N^(j+1)*p = p^2*N^(j+1) by ring]
  exact ⟨(natDegree_X_pow _).le,by rw [coeff_X_pow_self]⟩

lemma stretchAux_degree (j : ℕ) :
    ((WittVector.frobenius (stretchAux p N k)).coeff j).natDegree ≤
      p^2*tailPower N j := by
  cases j with
  | zero => simp [coeff_frobenius_charP,stretchAux]
  | succ j => exact (stretchAux_top j).1

lemma stretchPoly_top (hN : stretchSize k p h N) (z : k) (hj : j < h) :
    TopAt ((stretchPoly p N z).coeff j) (p^2*tailPower N j)
      ((z^p+1)^tailPower p j) := by
  cases j with
  | zero =>
    simp [stretchPoly,WittVector.mul_coeff_zero,stretchAux,
      coeff_frobenius_charP,B_zero,tailPower,TopAt]
  | succ j =>
    have H := hN _ (mem_range.mpr hj)
    have hu (i : ℕ) (hi : i ≤ j) :
        (arcPoly p N z i).natDegree ≤ p^2 * tailPower N i :=
      (arcPoly_top (hN i (mem_range.mpr (by omega))).1 z).1
    have hs := multiply_top (WittVector.frobenius (B (arcAxis p N z))) _
      _ _ (by rw [coeff_frobenius_charP,B_zero,one_pow])
      (by simp [coeff_frobenius_charP,stretchAux]) H.2 hu
      (fun i _ => stretchAux_degree i) (arcPoly_top H.1 z) (stretchAux_top j)
    simp only [tailPower,Nat.succ_ne_zero,ite_false] at hs ⊢
    rw [add_pow_char_pow,← pow_mul,one_pow]
    exact hs

lemma stretchLead_prod (p : ℕ) (e : Exp) (x : k) :
    (∏ j ∈ e.support, (x^(tailPower p j)) ^ e j) = x^(tailWt p e) := by
  rw [← tailPower_sum,Finsupp.sum]
  simp_rw [← pow_mul]
  exact Finset.prod_pow_eq_pow_sum e.support _ _

end ABCHeight.WittArc
