import WittEndGrid
import Mathlib.Algebra.Polynomial.Expand

/-!
# Separating index residue classes

The Teichmüller shift depends on x only through x^p. Every term in the
univariate opposite expression therefore has exponent congruent modulo
p to its external index. No cancellation between those classes is needed.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial WittVector

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {I : Finset ℕ}
    {f : ℕ → MP k} {m : ℕ}

omit [Fact p.Prime] in
theorem tailWt_dvd (p : ℕ) (d : Exp) : p ∣ tailWt p d := by
  apply Finset.dvd_sum
  intro j _
  change p ∣ (if j = 0 then 0 else p^j * d j)
  split
  · exact dvd_zero _
  · next hj => exact dvd_mul_of_dvd_left (dvd_pow_self _ hj) _

omit [Fact p.Prime] in
theorem wt_mod (p : ℕ) (d : Exp) : wt p d % p = d 0 % p := by
  obtain ⟨z,hz⟩ := tailWt_dvd p d
  rw [end_wt_split,hz,Nat.add_mul_mod_self_left]

def shiftPolynomial (W : WittVector p k) (P : MP k) : Polynomial k :=
  MvPolynomial.eval₂Hom C
    (WittVector.map C W + teichmuller p (X : Polynomial k)).coeff P

theorem shiftPolynomial_eval (W : WittVector p k) (P : MP k) (x : k) :
    (shiftPolynomial W P).eval x = MvPolynomial.eval (W + teichmuller p x).coeff P := by
  let φ := evalRingHom x
  have hc : φ.comp C = RingHom.id k := RingHom.ext fun t => eval_C
  have hw : WittVector.map φ (WittVector.map C W) = W := by
    ext j
    exact eval_C
  change φ (MvPolynomial.eval₂Hom C
    (WittVector.map C W + teichmuller p (X : Polynomial k)).coeff P) = _
  rw [MvPolynomial.map_eval₂Hom,hc]
  simp_rw [← WittVector.map_coeff,map_add,map_teichmuller,hw]
  rw [show φ X = x from eval_X]
  rfl

theorem shiftPolynomial_gap (W : WittVector p k) (P : MP k) (i j : ℕ)
    (hj : i % p ≠ j % p) :
    (X^i * expand k p (shiftPolynomial W P)).coeff j = 0 := by
  rw [coeff_X_pow_mul']
  split
  · next hi =>
    rw [coeff_expand (Fact.out : p.Prime).pos]
    apply ite_eq_right
    rintro ⟨z,hz⟩
    have he : j = i+p*z := by rw [← hz,Nat.add_sub_of_le hi]
    exact hj (by rw [he,Nat.add_mul_mod_self_left])
  · rfl

/-- A residue class can be taken separately in the opposite condition. -/
theorem Opposite.residue [Infinite k] (hm : Opposite p I f m) (r : ℕ) :
    Opposite p (I.filter fun i => i%p = r) f m := by
  intro W
  let A (i : ℕ) := X^i * expand k p (shiftPolynomial W (f i))
  have hA (i : ℕ) (x : k) :
      (A i).eval x = x^i * MvPolynomial.eval (W + teichmuller p (x^p)).coeff (f i) := by
    rw [show A i = _ from rfl,eval_mul,eval_pow,eval_X,expand_eq_comp_X_pow,eval_comp,
      eval_pow,eval_X,shiftPolynomial_eval]
  obtain ⟨P,hP,hval⟩ := hm W
  have hf : P = ∑ i ∈ I, A i := by
    apply Polynomial.funext
    intro x
    simp only [hval,eval_finsetSum,hA]
  refine ⟨∑ i ∈ I with i%p = r, A i, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [finsetSum_coeff]
    by_cases h : j%p = r
    · have hzero := coeff_eq_zero_of_natDegree_lt (hP.trans_lt hj)
      rw [hf,finsetSum_coeff] at hzero
      refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) hzero
      intro i hi hne
      exact shiftPolynomial_gap W (f i) i j (fun he => hne (mem_filter.mpr ⟨hi,he.trans h⟩))
    · apply Finset.sum_eq_zero
      intro i hi
      have hh := (mem_filter.mp hi).2
      exact shiftPolynomial_gap W (f i) i j (fun he => h (he.symm.trans hh))
  · intro x
    simp only [eval_finsetSum,hA]

end ABCHeight.WittArc
