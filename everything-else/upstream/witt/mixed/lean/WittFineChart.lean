import WittFineB

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Fine

open Finset MvPolynomial
variable {k : Type*} [Field k] {p h i r : ℕ} {a d : Exp} {Q R : MP k}

lemma energy_mod (p : ℕ) (a : Exp) : energy p a ≡ wt p a + p*a 1 [MOD p^2] := by
  induction a using Finsupp.induction with
  | zero => simp [energy,wt,Nat.ModEq]
  | single_add j u a _ _ ih =>
    rw [energy_add,wt_add,Finsupp.add_apply,mul_add,add_add_add_comm]
    apply Nat.ModEq.add _ ih
    rw [energy_single,weight_single]
    match j with
    | 0 => simp [Nat.ModEq]
    | 1 => simp [two_mul,Nat.ModEq]
    | j+2 =>
      rw [Finsupp.single_eq_of_ne (show 1 ≠ j+2 by omega),mul_zero,add_zero]
      have he : p^(j+2)*u ≡ 0 [MOD p^2] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)
      exact ((he.mul_left _).trans (by rw [mul_zero] : (j+2+1)*0 ≡ 0 [MOD p^2])).trans he.symm

def selectA (p r : ℕ) (Q : MP k) : MP k :=
  selectTerms Q (Q.support.filter fun e => energy p e % p^2 = r)

lemma selectA_mem (p r : ℕ) (Q : MP k) (d : Exp) :
    d ∈ (selectA p r Q).support ↔ d ∈ Q.support ∧ energy p d % p^2 = r := by
  rw [selectA,mem_selectTerms,mem_filter]
  exact ⟨fun h => h.1,fun h => ⟨h,h.1⟩⟩

lemma selectA_coeff (p r : ℕ) (Q : MP k) (d : Exp) (hd : d ∈ (selectA p r Q).support) :
    (selectA p r Q).coeff d = Q.coeff d := by
  rw [selectA,coeff_selectTerms,ite_eq_left (mem_filter.mpr ((selectA_mem ..).mp hd))]

lemma selectA_visible (hv : Visible p Q a) : Visible p (selectA p (energy p a%p^2) Q) a := by
  unfold Visible at hv ⊢
  have hh : (selectA p (energy p a%p^2) Q).support.filter
      (fun e => wt p e = wt p a ∧ energy p e = energy p a) =
      Q.support.filter (fun e => wt p e = wt p a ∧ energy p e = energy p a) := by
    ext d
    rw [mem_filter,selectA_mem,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2.2]⟩,h.2⟩⟩
  rw [← hh] at hv
  exact ne_of_eq_of_ne (sum_congr rfl fun _ hd => selectA_coeff _ _ _ _ (mem_filter.mp hd).1) hv

lemma trim_coeff (h : ℕ) (Q : MP k) (d : Exp) [Decidable (Fits h d)] :
    (trim h Q).coeff d = if Fits h d then Q.coeff d else 0 := by
  classical
  rw [trim,coeff_selectTerms]
  by_cases hd : d ∈ Q.support
  · simp [hd]
  · simp [hd,notMem_support_iff.mp hd]

variable [Fact p.Prime] [CharP k p]

def basisMap (p : ℕ) [Fact p.Prime] [CharP k p] : MP k →+* MP k :=
  eval₂Hom C (B (WittVector.mk p X : WittVector p (MP k))).coeff

lemma basisMap_mono (p : ℕ) [Fact p.Prime] [CharP k p] (e : Exp) (c : k) :
    Tone p (e 1) (basisMap p (monomial e c)) := by
  induction e using Finsupp.induction with
  | zero =>
    rw [monomial_zero',basisMap,eval₂Hom_C,Finsupp.zero_apply]
    exact Tone.constant p _
  | single_add j u e _ _ ih =>
    have hv : Tone p (if j=1 then 1 else 0) (basisMap p (X j : MP k)) := by
      rw [basisMap,eval₂Hom_X']
      exact tone_B p j
    rw [monomial_single_add,map_mul,map_pow,Finsupp.add_apply]
    have H := (hv.pow u).mul ih
    by_cases hj : j=1
    · simpa [hj] using H
    · simpa [hj] using H

lemma basisMap_congr (p : ℕ) [Fact p.Prime] [CharP k p] {e d : Exp} {c : k}
    (h : (basisMap p (monomial e c)).coeff d ≠ 0) :
    Index p (wt p e) d ≡ energy p e [MOD p^2] := by
  have he := basisMap_mono p e c d (mem_support_iff.mpr h)
  have hw : wt p d ≡ d 0 [MOD p] := wt_mod p d
  rw [Index]
  apply Nat.ModEq.trans _ (energy_mod p e).symm
  rw [pow_two]
  exact ((hw.trans he).mul_left' p).add_left _

lemma expand_chart (p : ℕ) [Fact p.Prime] [CharP k p] (h i : ℕ) (Q : MP k)
    (d : Exp) [Decidable (Fits h d)] :
    (chart p h Q i).coeff d = if Fits h d then
      ∑ e ∈ Q.support, if wt p e = i then
        (basisMap p (monomial e (Q.coeff e))).coeff d else 0 else 0 := by
  rw [chart,trim_coeff,layer,selectTerms,map_sum,coeff_sum,sum_filter]
  rfl

lemma chart_selectA (p : ℕ) [Fact p.Prime] [CharP k p] (h i r : ℕ) (Q : MP k) (d : Exp) :
    (chart p h (selectA p r Q) i).coeff d =
      if Index p i d % p^2 = r then (chart p h Q i).coeff d else 0 := by
  classical
  rw [expand_chart,expand_chart]
  split
  next hf =>
    have hs : (selectA p r Q).support = Q.support.filter (fun e => energy p e%p^2=r) := by
      ext t
      rw [selectA_mem,mem_filter]
    rw [hs,sum_filter]
    by_cases hI : Index p i d%p^2 = r
    · rw [ite_eq_left hI]
      refine sum_congr rfl fun e he => ?_
      split
      · next h =>
        rw [selectA_coeff p r Q e ((selectA_mem ..).mpr ⟨he,h⟩)]
      · next h =>
        split
        · next hw =>
          symm
          by_contra hn
          exact h (by rw [← basisMap_congr p hn,hw,hI])
        · rfl
    · rw [ite_eq_right hI]
      apply sum_eq_zero
      intro e he
      split
      · next h =>
        split
        · next hw =>
          by_contra hn
          exact hI (by rw [← hw,basisMap_congr p hn,h])
        · rfl
      · rfl
  next hf => simp

lemma chart_weights (hd : d ∈ (chart p h Q i).support) : i ∈ weights p Q := by
  classical
  by_contra hi
  rw [mem_support_iff,expand_chart] at hd
  apply hd
  split
  · exact sum_eq_zero fun e he => ite_eq_right (fun hh => hi (mem_image.mpr ⟨e,he,hh⟩))
  · rfl

end ABCHeight.InverseWitt.Mixed.Fine
