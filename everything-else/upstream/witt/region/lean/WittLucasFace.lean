import WittLucasDual
import WittFourFace

/-! # Any surviving binomial coefficient controls the gap on a face -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] {p a b l D j : ℕ} [Fact p.Prime] [CharP k p]
    {N i : ℕ} {d : Exp} {I : Finset ℕ} {f : ℕ → MP k}

lemma Leading.lucas_gap (hl : Leading p N I f i d)
    (hdeg : (endPoly p N I f i d).natDegree ≤ i+p*b)
    (hD : d 0+D = a+b)
    (hs : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ a)
    (hj : ¬ p ∣ a.choose j)
    (hg : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ j → deltaFace d u ≤ l) :
    j ≤ l+D := by
  by_cases hra : l ≤ a
  · let S := endFace p N I f i d
    let W (b : ℕ) (u : EndTerm) := faceCore b (deltaFace d u) ((f u.1).coeff u.2)
    let Q := ∑ u ∈ S, W a u
    let P := ∑ u ∈ S, if deltaFace d u ≤ l then W l u else 0
    have he : endPoly p N I f i d * (1+X^p)^a =
        X^i * (1+X^p)^(d 0) * expand k p Q := by
      unfold Q W S
      rw [endPoly,map_sum,Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl
      intro u hu
      obtain ⟨he,hz⟩ := hl.face_index hu
      have ht : deltaFace d u ≤ d 0 := Nat.sub_le ..
      have hr : d 0-deltaFace d u+a = d 0+(a-deltaFace d u) := by
        have := hs u hu
        omega
      rw [he,hz,pow_add,faceCore_expand,facePiece]
      calc
        _ = X^i*X^(p*deltaFace d u)*C ((f (i+p*deltaFace d u)).coeff u.2)*
            (1+X^p)^(d 0-deltaFace d u+a) := by rw [pow_add]; ring
        _ = _ := by rw [hr,pow_add]; ring
    have hn := mul_ne_zero hl.endPoly_ne (unit_nonzero (p := p) a)
    rw [he] at hn
    have hQ := (mul_ne_zero_iff.mp hn).2
    have ht := congrArg natDegree he
    rw [natDegree_mul hl.endPoly_ne (unit_nonzero _),unit_degree,
      natDegree_mul (mul_ne_zero_iff.mp hn).1 hQ,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (unit_nonzero _),natDegree_X_pow,unit_degree,
      natDegree_expand,mul_comm Q.natDegree p] at ht
    have hle : Q.natDegree ≤ D := by
      have hv := congrArg (p * ·) hD
      rw [mul_add,mul_add] at hv
      exact Nat.le_of_mul_le_mul_left (by omega : p*Q.natDegree ≤ p*D)
        (Fact.out : p.Prime).pos
    have h0 : Q.coeff 0 ≠ 0 := by
      have hp := (Fact.out : p.Prime).pos
      have hu := congrArg (fun A : Polynomial k => A.coeff i) he
      rw [mul_assoc, coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hu
      rw [endPoly,Finset.sum_mul,finsetSum_coeff] at hu
      have hi : (⟨i,d⟩ : EndTerm) ∈ endFace p N I f i d :=
        endFace_mem.mpr ⟨⟨hl.1,rfl⟩,rfl⟩
      rw [Finset.sum_eq_single_of_mem _ hi] at hu
      · dsimp only at hu
        rw [mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,mul_coeff_zero,
          mul_coeff_zero,mul_coeff_zero,coeff_expand hp,ite_eq_left (dvd_zero _),
          Nat.zero_div] at hu
        intro hz
        simp [coeff_zero_eq_eval_zero,zero_pow hp.ne'] at hu
        exact MvPolynomial.mem_support_iff.mp hl.1.2 (hu.trans (by simpa [coeff_zero_eq_eval_zero] using hz))
      · intro u hm hne
        have hu : i < u.1 := lt_of_le_of_ne (hl.endFace_data hm).1
          (fun he => hne (hl.endFace_unique hm he.symm))
        rw [mul_assoc,coeff_X_pow_mul',ite_eq_right (not_le_of_gt hu)]
    apply lucas_reversed_gap hle h0 (P := P) _ _ hj
    · apply natDegree_sum_le_of_forall_le
      intro u _
      split
      · next hu => exact faceCore_degree _ hu
      · simp
    · unfold P Q
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro u hu
      exact faceCore_cut _ hra (fun h => hg u hu (by omega))
  · have hja : j ≤ a := by
      by_contra! h
      exact hj (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)
    omega

end ABCHeight.WittArc
