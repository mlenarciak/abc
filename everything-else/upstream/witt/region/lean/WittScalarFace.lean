import WittScalarLucas

/-! # Interpolation at the endpoint with a distinguished scalar term -/

noncomputable section
namespace ABCHeight.WittArc.Scalar

open Polynomial Finset Spine
variable {k : Type*} [Field k] {p a r q t j s i N v D : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {d : Exp}

lemma coeff_padded (c : k) (hi : i+p*a = D) (hr : D ≤ r) (hj : j ≤ q) :
    ((X^i * (C c * (1+X^p)^a)) * (1+X)^(r-D+q) : Polynomial k).coeff (r+j)
       = c * ((r-i+q).choose (q-j) : k) := by
  have he : (1 + X^p : Polynomial k) = (1+X)^p := by
    rw [← frobenius_def p (1+X : Polynomial k),map_add,map_one,frobenius_def]
  rw [mul_assoc,mul_assoc,he,← pow_mul,← pow_add,
      show p*a+(r-D+q)=r-i+q by omega,
      coeff_X_pow_mul',ite_eq_left (by omega : i ≤ r+j),coeff_C_mul,
      coeff_one_add_X_pow,
      show r+j-i=(r-i+q)-(q-j) by omega, Nat.choose_symm (by omega : q-j ≤ r-i+q)]

omit [CharP k p] in
lemma bin_zero (hi : j < i) (hi' : i ≤ q) (hr : q < p^s) :
    p ∣ (p^s-i+q).choose (q-j) := by
  by_contra hbad
  rw [Spine.small_digits (by omega : q-j < p^s),
      show p^s-i+q = q-i+p^s by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : q-i < p^s)]
      at hbad
  have := bin_le hbad
  omega

lemma detector [Infinite k] (hl : Leading p N I f i d) (hm : Opposite p I f v)
    (hN : endSize p I f N) (hq : q < D) (hj : j ≤ q)
    (hr : D ≤ p^s) (hbin : ¬ p ∣ (p^s-D+q).choose (q-j))
    (hD : (⟨D,0⟩ : EndTerm) ∈ endFace p N I f i d)
    (hb : ∀ u ∈ endFace p N I f i d, u ≠ ⟨D,0⟩ → j < u.1 ∧ u.1 ≤ q) :
    D+j ≤ q+v := by
  have ht := hl.endFace_data hD
  have hidx : Index p i d = D := by simpa [Index,wt,Finsupp.sum] using (endFace_mem.mp hD).1.2.symm
  have hz : tailWt p d = 0 := by simpa [tailWt,Finsupp.sum] using ht.2.1.symm
  let L := p^s-D+q
  have hc : ((endPoly p N I f i d)*(1+X)^L).coeff (p^s+j) ≠ 0 := by
    rw [endPoly,sum_mul,finsetSum_coeff,Finset.sum_eq_single_of_mem _ hD]
    · dsimp only [L]
      rw [coeff_padded (D := D) _ (by simp) hr hj]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp (endFace_mem.mp hD).1.1.2)
        (by rwa [Ne,CharP.cast_eq_zero_iff k p])
    · intro u hu hne
      obtain ⟨hu1,hu2⟩ := hb u hu hne
      have hw : u.1+p*(u.2 0) = D := by
        simpa [hidx,hz] using (hl.endFace_data hu).2.2.symm
      rw [coeff_padded _ hw hr hj,
          (CharP.cast_eq_zero_iff k p _).mpr (bin_zero hu1 hu2 (hq.trans_le hr)),mul_zero]
  have he := (le_natDegree_of_ne_zero hc).trans
    (natDegree_mul_le.trans (Nat.add_le_add (hl.endPoly_upper hm hN)
      (show ((1+X)^L : Polynomial k).natDegree ≤ L by
        rw [natDegree_pow]; simp)))
  unfold L at he
  omega

end ABCHeight.WittArc.Scalar
