module
public import MixedIntegrate

/-! Assemble a graded polynomial-valued intertwiner from its coefficient functionals. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed

open MvPolynomial OAI.NumberTheory.ABC.Polar
variable {I J K : Type} [Field K] {safe : Mon I → Prop}
    {w : I → ℕ} {W : J → ℕ} {E : J → Poly I K} {D : ℕ}

theorem extend_zero {v : Vec I K} {p : Poly I K} (h : ∀ m ∈ p.support, v m = 0) :
    extend v p = 0 := by
  rw [extend_sum]
  exact Finset.sum_eq_zero fun m hm => by rw [h m hm, smul_zero]

theorem retract [Finite J] (hs : safe 0) (hW : ∀ j, 0 < W j)
    (hE : ∀ a, IsWeightedHomogeneous w (E a) (W a))
    (h : Potentials safe w W E D)
    (cap : I → ℕ) (hcap : ∀ i m, ¬safe (Finsupp.single i (cap i) + m)) :
    ∃ r : Retraction w W E D cap, ∀ g, (∀ d ∈ g.support, ¬ safe d) → r.L g = 0 := by
  classical
  obtain ⟨v,hv⟩ := integrate hs hW hE h
  let S := (Finsupp.finite_of_nat_weight_le W (fun j => (hW j).ne') D).toFinset
  have smem (m : Mon J) : m ∈ S ↔ wt W m ≤ D := Set.Finite.mem_toFinset _
  let f : Poly I K →ₗ[K] Poly J K := ∑ m ∈ S, (monomial m).comp (extend (v m))
  have cf (m : Mon J) (p : Poly I K) :
      (f p).coeff m = if m ∈ S then extend (v m) p else 0 := by
    simp [f, LinearMap.sum_apply, coeff_monomial]
  have fk (p : Poly I K) (hp : ∀ d ∈ p.support, ¬ safe d) : f p = 0 := by
    ext m
    rw [cf]
    change _ = (0 : K)
    split
    · rename_i hm
      apply extend_zero
      intro d hd
      by_contra hn
      exact hp d hd ((hv.2 m ((smem m).mp hm)).1 _ hn).1
    · rfl
  have fg {p : Poly I K} {d : ℕ} (hp : IsWeightedHomogeneous w p d) :
      IsWeightedHomogeneous W (f p) d := by
    intro m hm
    rw [cf] at hm
    by_cases hmem : m ∈ S
    · rw [ite_eq_left hmem] at hm
      by_contra hn
      apply hm
      apply extend_zero
      intro u hu
      by_contra hw'
      have h1 := ((hv.2 m ((smem m).mp hmem)).1 u hw').2
      have h2 : wt w u = d := hp (mem_support_iff.mp hu)
      exact hn (by change wt W m = d; rw [← h1, add_zero, h2])
    · exact False.elim (hm (ite_eq_right hmem))
  have hone : f 1 = 1 := by
    ext m
    rw [cf, MvPolynomial.one_def, extend_monomial, one_smul,
      MvPolynomial.one_def, coeff_monomial]
    by_cases hm : m = 0
    · subst m
      simp only [smem, map_zero, Nat.zero_le, ite_true, hv.1]
    · rw [ite_eq_right (Ne.symm hm)]
      split
      · rename_i hs'
        by_contra hn
        have h1 := ((hv.2 m ((smem m).mp hs')).1 _ hn).2
        rw [map_zero, zero_add] at h1
        exact hm (wt_zero hW h1.symm)
      · rfl
  have fc (i : I) (p : Poly I K) : f (X i ^ cap i * p) = 0 := by
    rw [X_pow_eq_monomial, p.as_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [monomial_mul_monomial]
    exact fk _ fun d hd => by
      have he := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [he]
      exact hcap i m
  have fi (a : J) {p : Poly I K} {d : ℕ} (hp : IsWeightedHomogeneous w p d)
      (hd : W a + d ≤ D) : f (E a * p) = X a * f p := by
    ext m
    by_cases hm : wt W m ≤ D
    · rw [cf, ite_eq_left ((smem m).mpr hm), mul_comm (E a), ← extend_act,
           (hv.2 m hm).2 a, MvPolynomial.X, coeff_monomial_mul', one_mul]
      change _ = if unitMon a ≤ m then (f p).coeff (m - unitMon a) else 0
      unfold face
      split
      · rename_i ha
        have := wt_strip W ha
        rw [cf, ite_eq_left ((smem _).mpr (by omega))]
      · exact extend_zero fun _ _ => rfl
    · rw [cf, ite_eq_right (mt ((smem m).mp) hm)]
      by_contra hn
      have he : wt W m = W a + d := ((isWeightedHomogeneous_X K W a).mul (fg hp)) (Ne.symm hn)
      exact hm (he.trans_le hd)
  exact ⟨⟨f,hone,fg,fi,fc⟩, fk⟩

end ABCHeight.Mixed
