import WeightedDefs

/-!
For odd arguments, charge 2 just once across all three factors of the
difference of eighth powers. This gives a coefficient of one in the
radical estimate, which matters at the exact logarithmic threshold.
-/
namespace WeightedABC
open UniqueFactorizationMonoid

private theorem fourth_odd {n : ℕ} (h : Odd n) : ∃ k, n^4 = 4*k+1 := by
  obtain ⟨a, ha⟩ : Odd (n ^ 2) := h.pow
  exact ⟨a^2+a, by rw [show n^4 = (n^2)^2 by ring, ha]; ring⟩

private theorem half_kernel {r s : ℕ} (hr : Odd r) (hs : Odd s) :
    ∃ z d, r^4 + s^4 = z^2 * (2*d) ∧ D r s = 2*d := by
  obtain ⟨a, ha⟩ := fourth_odd hr
  obtain ⟨b, hb⟩ := fourth_odd hs
  obtain ⟨z, hz, _⟩ := TriangleKernel.representation (r^4+s^4)
  change z^2 * D r s = r^4+s^4 at hz
  have he : 2 ∣ z^2 * D r s := by rw [hz, ha, hb]; omega
  rcases Nat.prime_two.dvd_mul.mp he with hz2 | ⟨d,hd⟩
  · obtain ⟨w, hw⟩ := Nat.prime_two.dvd_of_dvd_pow hz2
    have hh : 4 ∣ r^4+s^4 := ⟨w^2 * D r s, by rw [← hz, hw]; ring⟩
    rw [ha,hb] at hh
    omega
  · exact ⟨z, d, by rw [← hd, hz], hd⟩

theorem odd_radical {r s : ℕ} (hs : 0 < s) (h : s < r) (ho : Odd r) (hp : Odd s) :
    ((radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) ≤ (r:ℝ)^4 * W r s := by
  let T := (r-s)*(r+s)
  have hr : 0 < r := by omega
  have hsub : 0 < r - s := by omega
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨t, ht⟩ : 2 ∣ T := dvd_mul_of_dvd_right (even_iff_two_dvd.mp (ho.add_odd hp)) _
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp ((show Odd (r^2) from ho.pow).add_odd (show Odd (s^2) from hp.pow))
  obtain ⟨z, d, hz, hd⟩ := half_kernel ho hp
  have hvp : 0 < v := by
    have : 0 < r^2 + s^2 := by positivity
    omega
  have hzp : 0 < z*d := by
    have hpos : 0 < z^2 * (2*d) := by rw [← hz]; positivity
    by_contra! hzd
    rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hzd) with h0 | h0 <;> simp [h0] at hpos
  have eq : r^8 - s^8 = T * (r^2+s^2) * (r^4+s^4) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    dsimp [T]
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left (by omega) 8)]
    ring
  have dvd : s^8 * (r^8-s^8) * r^8 ∣ (r*s*T*(v*(z*d)))^8 := by
    refine ⟨32*t^7*v^7*z^6*d^7, ?_⟩
    rw [eq, ht, hv, hz]
    ring
  have hb : radical (s^8 * (r^8-s^8) * r^8) ≤ J r s * (v*(z*d)) := by
    have he := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical dvd (by positivity))
    rw [radical_pow _ (by decide : 8 ≠ 0)] at he
    have hJ : radical (r*s*T) = J r s := by unfold J T; congr 1; ring
    exact he.trans ((Nat.le_of_dvd (by positivity) radical_mul_dvd).trans
      (Nat.mul_le_mul hJ.le (Nat.radical_le_self_iff.mpr (by positivity))))
  have hvle : v ≤ r^2 := by have := Nat.pow_le_pow_left h.le 2; omega
  have hsq : (z*d)^2 ≤ r^4 * D r s := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ = (r^4 + s^4) * D r s := by rw [hz, hd]; ring
      _ ≤ 4 * (r^4 * D r s) := by
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        have := Nat.pow_le_pow_left h.le 4
        omega
  have hzle : ((z*d : ℕ) : ℝ) ≤ (r:ℝ)^2 * Real.sqrt (D r s) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    exact_mod_cast hsq
  calc
    _ ≤ (J r s : ℝ) * ((v : ℝ) * ((z*d : ℕ) : ℝ)) := by exact_mod_cast hb
    _ ≤ (J r s : ℝ) * ((r : ℝ)^2 * ((r : ℝ)^2 * Real.sqrt (D r s))) := by
      gcongr
      exact_mod_cast hvle
    _ = _ := by unfold W; ring

#print axioms odd_radical

end WeightedABC
