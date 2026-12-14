import WittBoundaryCore

/-!
# Simultaneous visibility at the boundary

One Witt vector with hth coordinate zero witnesses every nonempty
exponent slice of the same weighted-homogeneous polynomial.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial WittVector

variable {k : Type*} [Field k] {p h i : ℕ} {P : MP k} {d : Exp}

def boundarySlice (p h : ℕ) (P : MP k) (d : Exp) :=
  selectTerms P (P.support.filter fun e => boundaryWt p h e = boundaryWt p h d)

theorem boundarySlice_ne (p h : ℕ) (hd : d ∈ P.support) :
    boundarySlice p h P d ≠ 0 := by
  have hh : d ∈ (boundarySlice p h P d).support :=
    (mem_selectTerms ..).mpr ⟨mem_filter.mpr ⟨hd,rfl⟩,hd⟩
  intro hz
  simp [hz] at hh

theorem boundarySlices_visible [Infinite k] (p h : ℕ) (P : MP k) :
    ∃ v : ℕ → k, ∀ d ∈ P.support, MvPolynomial.eval v (boundarySlice p h P d) ≠ 0 := by
  let G := ∏ d ∈ P.support, boundarySlice p h P d
  have hn : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hd => boundarySlice_ne p h hd
  have hex : ∃ v : ℕ → k, MvPolynomial.eval v G ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun v => by rw [h, map_zero])
  obtain ⟨v,hv⟩ := hex
  unfold G at hv
  rw [map_prod, Finset.prod_ne_zero_iff] at hv
  exact ⟨v,hv⟩

variable [Fact p.Prime]

theorem boundarySlice_eval (hw : ∀ e ∈ P.support, wt p e = i) (hd : d ∈ P.support)
    (h : ℕ) (v : ℕ → k) :
    MvPolynomial.eval v (boundarySlice p h P d) =
      v h ^ d h * (boundaryPoly p h P v).coeff (i - p^h * d h) := by
  have hpow : i - p^h * d h = boundaryWt p h d := by
    have H := boundary_split p h d
    rw [hw d hd] at H
    omega
  rw [hpow,boundarySlice,selectTerms,map_sum,sum_filter,
    boundaryPoly,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [coeff_C_mul_X_pow]
  by_cases hh : boundaryWt p h e = boundaryWt p h d
  · have htop : e h = d h := by
      have E := boundary_split p h e
      have D := boundary_split p h d
      rw [hw _ he,hh] at E
      rw [hw _ hd] at D
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _)
        (Nat.add_right_cancel (E.symm.trans D))
    rw [ite_eq_left hh,ite_eq_left hh.symm,MvPolynomial.eval_monomial,Finsupp.prod,
      boundary_product h v e,htop]
    ring
  · rw [ite_eq_right hh,ite_eq_right (Ne.symm hh),mul_zero]

variable [Infinite k] [CharP k p]

theorem boundary_plane (hP : ∀ e ∈ P.support, Fits (h+1) e) (v : ℕ → k) :
    (plane h P (boundaryVector p h v)).map (evalRingHom 0) = boundaryPoly p h P v := by
  apply Polynomial.funext
  intro u
  rw [plane_eval,boundary_eval hP]

theorem simultaneous_boundary (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (hw : ∀ e ∈ P.support, wt p e = i) :
    ∃ R : WittVector p k, R.coeff h = 0 ∧ ∀ d ∈ P.support,
      ((plane h P R).map (evalRingHom 0)).coeff (i - p^h * d h) ≠ 0 := by
  obtain ⟨v,hv⟩ := boundarySlices_visible p h P
  refine ⟨boundaryVector p h v,boundaryVector_top ..,fun d hd => ?_⟩
  rw [boundary_plane hP]
  intro hz
  exact hv d hd (by rw [boundarySlice_eval hw hd, hz, mul_zero])

theorem boundary_witness (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (hw : ∀ e ∈ P.support, wt p e = i) (hd : d ∈ P.support) :
    ∃ R : WittVector p k, ((plane h P R).map (evalRingHom 0)).coeff (i - p^h * d h) ≠ 0 := by
  obtain ⟨R,_,hR⟩ := simultaneous_boundary hP hw
  exact ⟨R,hR d hd⟩

end ABCHeight.WittArc
