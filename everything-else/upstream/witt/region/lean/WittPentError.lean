import WittPentCorrection

/-! # The error at the first unfilled position of the binomial -/

noncomputable section
namespace ABCHeight.WittArc.Pent

variable {k : Type*} [Field k] {p u v n q y h : ℕ} {Y Q L H J G Z : MP k}

lemma gap_digit (hv : v < p) (hQ : Cost p q Q) (hE : Cost p q (G-Q*Z^p))
    {T : MP k} (ht : Cost p (p-fine p v) (Z^p-T)) :
    Cost p (q+p-fine p v) (G-Q*T) := by
  have hw := (fine_le p v).trans hv.le
  rw [show G-Q*T = (G-Q*Z^p)+Q*(Z^p-T) by ring]
  exact (hE.mono (by omega)).add ((hQ.mul ht).mono (by omega))

lemma error_position [Fact p.Prime] (hu : cDigit p ≤ u) (hv : v < p)
    (hQ : Cost p q Q) (hH : Cost p h H) (hJ0 : fine p v = 0 → J = 0)
    (hJ : 0 < fine p v → fine p v ≤ h ∧ Cost p (h-fine p v) (H-Q*J)) :
    fine p v ≤ h ∧
    Cost p (q*(3*(u-cut p u))+h-fine p v) (Q^(3*(u-cut p u))*H-Q^p*J) := by
  by_cases hw : 0 < fine p v
  · obtain ⟨hl,he⟩ := hJ hw
    refine ⟨hl,?_⟩
    have hu' : 3*(u-cut p u)+1=p := by
      have := (fine_shape hv hw).1
      unfold cut
      omega
    rw [show Q^p = Q^(3*(u-cut p u))*Q by rw [← pow_succ,hu'],mul_assoc,← mul_sub]
    exact ((hQ.pow _).mul he).mono (by omega)
  · have hh : fine p v = 0 := by omega
    rw [hJ0 hh,mul_zero,sub_zero,hh,Nat.sub_zero]
    exact ⟨Nat.zero_le _,(hQ.pow _).mul hH⟩

lemma error_times (hv : v < p) {T D : MP k} (hD : Cost p n D)
    (hQ : Cost p q Q) (hE : Cost p q (G-Q*Z^p))
    (ht : Cost p (p-fine p v) (Z^p-T)) :
    fine p v ≤ n+(q+p) ∧ Cost p (n+(q+p)-fine p v) (D*G-Q*(D*T)) := by
  have hw := (fine_le p v).trans hv.le
  rw [mul_left_comm Q D,← mul_sub]
  exact ⟨by omega,(hD.mul (gap_digit hv hQ hE ht)).mono (by omega)⟩

end ABCHeight.WittArc.Pent
