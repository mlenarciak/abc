import TrinomialKummerDiscriminant

/-!
The critical-point and contact identities for the Kummer trinomial.
They hold over the characteristic-zero field or a residue field satisfying
the stated nonvanishing assumptions.
-/

open Polynomial
namespace TrinomialKummer

noncomputable section
variable {F : Type*} [Field F]

theorem root_identity {e b : ℕ} (hb : 0 < b) {t v k : F} (hk : k ≠ 0)
    (ht : eval t (tri e b v k) = 0) :
    t ≠ 0 ∧ t^(e+b) - v*t^b + k = 0 := by
  rw [tri, eval_add, eval_sub, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X] at ht
  refine ⟨?_,ht⟩
  rintro rfl
  rw [zero_pow hb.ne', zero_pow (show e+b ≠ 0 by omega), mul_zero,
      sub_zero, zero_add] at ht
  exact hk ht

theorem root_contact {e b j : ℕ} (hb : 0 < b) (hj : j ∣ e)
    {t θ k : F} (hk : k ≠ 0) (ht : eval t (tri e b (θ^j) k) = 0) :
    1 - (θ / t^(e/j))^j = -k/t^(e+b) := by
  obtain ⟨ht0,h⟩ := root_identity hb hk ht
  rw [div_pow, ← pow_mul, Nat.div_mul_cancel hj, pow_add]
  rw [pow_add] at h
  field_simp
  linear_combination h
/-- Simultaneous vanishing gives two coprime power values and the
second derivative is a unit at good reduction. -/
theorem critical_root {e b : ℕ} (hb : 0 < b)
    {t v k : F} (hk : k ≠ 0) (hc : ((e+b : ℕ) : F) ≠ 0)
    (he : (e : F) ≠ 0)
    (ht : eval t (tri e b v k) = 0)
    (hd : eval t (derivative (tri e b v k)) = 0) :
    t ≠ 0 ∧ t^e = (b : F)/((e+b : ℕ) : F) * v ∧
    t^b = k/(v - (b : F)/((e+b : ℕ) : F) * v) ∧
    eval t (derivative (derivative (tri e b v k))) ≠ 0 := by
  obtain ⟨ht0,h⟩ := root_identity hb hk ht
  rw [tri_derivative hb e _ _ hc, eval_mul, eval_C, eval_mul,
      eval_sub, eval_C, eval_pow, eval_pow, eval_X] at hd
  have hte := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hd).resolve_left hc)).resolve_left (pow_ne_zero _ ht0))
  rw [pow_add, hte] at h
  have hk' : t^b * (v - (b : F)/((e+b : ℕ) : F) * v) = k := by
    linear_combination -h
  have hnon := right_ne_zero_of_mul (hk'.symm ▸ hk :
       t^b * (v - (b : F)/((e+b : ℕ) : F) * v) ≠ 0)
  refine ⟨ht0,hte,(eq_div_iff hnon).mpr hk',?_⟩
  rw [tri_derivative hb e _ _ hc, derivative_C_mul, derivative_mul,
      derivative_sub, derivative_X_pow, derivative_X_pow, derivative_C]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_sub,
    hte, sub_self, mul_zero, zero_add, sub_zero]
  exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ ht0)
    (mul_ne_zero he (pow_ne_zero _ ht0)))
private theorem recover {e b : ℕ} (h : Nat.Coprime e b)
    {t s : F} (ht : t ≠ 0) (hs : s ≠ 0) (he : t^e = s^e) (hb : t^b = s^b) :
    t = s := by
  obtain ⟨u,v,huv⟩ := h.isCoprime
  have hex : ∀ a : F, a ≠ 0 → a = (a^e)^u * (a^b)^v := by
    intro a ha
    rw [← zpow_natCast a, ← zpow_natCast a, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ ha, mul_comm _ u, mul_comm _ v, huv, zpow_one]
  calc
    t = (t^e)^u * (t^b)^v := hex t ht
    _ = (s^e)^u * (s^b)^v := by rw [he,hb]
    _ = s := (hex s hs).symm

theorem critical_unique {e b : ℕ} (hb : 0 < b) (heb : Nat.Coprime e b)
    {t s v k : F} (hk : k ≠ 0) (hc : ((e+b : ℕ) : F) ≠ 0)
    (he : (e : F) ≠ 0)
    (ht : eval t (tri e b v k) = 0)
    (hdt : eval t (derivative (tri e b v k)) = 0)
    (hs : eval s (tri e b v k) = 0)
    (hds : eval s (derivative (tri e b v k)) = 0) :
    t = s := by
  obtain ⟨ht0,hte,htb,_⟩ := critical_root hb hk hc he ht hdt
  obtain ⟨hs0,hse,hsb,_⟩ := critical_root hb hk hc he hs hds
  exact recover heb ht0 hs0 (hte.trans hse.symm) (htb.trans hsb.symm)

end
end TrinomialKummer

#print axioms TrinomialKummer.root_contact
#print axioms TrinomialKummer.critical_root
#print axioms TrinomialKummer.critical_unique
