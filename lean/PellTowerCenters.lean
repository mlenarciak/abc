import Mathlib.Tactic

/-! The integer part of a Pell word with digits in alternating powers.
The input `hword` is the denominator-cleared identity from the digit matrices.
The arguments allow an arbitrary common base before forcing its residue. -/
namespace PellTowerCenters

/-- The Gram determinant removes the off-diagonal entry from the congruence. -/
theorem center_dvd (a h z p d c m t : ℤ) (hgram : p*c-d^2 = 1)
    (hword : a*c+h*d = a*z*p) (hrow : 2*t*d+c = p*m) :
    p ∣ 2*a*t-h := by
  refine ⟨(2*a*t-h)*c - d*(a*m-a*z), ?_⟩
  linear_combination -(2*a*t-h)*hgram - d*(a*hrow-hword)

/-- With a free initial digit `a`, the benchmark bounds `2*a*t` strictly
below the modulus. The comparison uses `p² > (26*a)³`. -/
theorem scaled_center_lt (a p d t : ℤ) (ha : 0 < a) (hp : 0 < p) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hsize : (t*p+d)^3 ≤ 13^3*p^4) (hsep : (26*a)^3 < p^2) :
    2*a*t < p := by
  have hcube : t^3 ≤ 13^3*p := by
    apply (mul_le_mul_iff_left₀ (pow_pos hp 3)).mp
    calc
      t^3*p^3 = (t*p)^3 := by ring
      _ ≤ (t*p+d)^3 := pow_le_pow_left₀ (mul_nonneg ht hp.le) (by omega) 3
      _ ≤ 13^3*p^4 := hsize
      _ = 13^3*p*p^3 := by ring
  by_contra! h
  have he := pow_le_pow_left₀ hp.le h 3
  have hf := mul_le_mul_of_nonneg_left hcube (pow_nonneg (by omega : 0 ≤ 2*a) 3)
  have hg := mul_lt_mul_of_pos_right hsep hp
  nlinarith only [he, hf, hg]

/-- The cleared center equality forces the divisibility `a ∣ f−1`. -/
theorem force_center (a f z p d c m t : ℤ) (ha : 0 < a) (hp : 0 < p)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hgram : p*c-d^2 = 1)
    (hword : a*c+(a^2*z+f-1)*d = a*z*p) (hrow : 2*t*d+c = p*m)
    (hsize : (t*p+d)^3 ≤ 13^3*p^4) (hsep : (26*a)^3 < p^2)
    (hlo : 0 ≤ a^2*z+f-1) (hhi : a^2*z+f-1 < p) :
    f-1 = a*(2*t-a*z) := by
  have he := Int.modEq_iff_dvd.mpr (center_dvd a (a^2*z+f-1) z p d c m t hgram hword hrow)
  change (a^2*z+f-1) % p = (2*a*t) % p at he
  have hleft := scaled_center_lt a p d t ha hp hd ht hsize hsep
  rw [Int.emod_eq_of_lt hlo hhi, Int.emod_eq_of_lt (by positivity) hleft] at he
  linarith

/-- Positive length and an integral center force both parameters even. -/
theorem center_even (a r t : ℤ) (n : ℕ) (ht : 2*t = a*(1+a*r)^(n+1)+r) :
    2 ∣ a ∧ 2 ∣ r := by
  have hpow (x : ZMod 2) (j : ℕ) : x^(j+1) = x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih]
      exact (by decide : ∀ z : ZMod 2, z*z=z) x
  have hz : ∀ x y : ZMod 2, x*(1+x*y)^(n+1)+y = 0 → x = 0 ∧ y = 0 := by
    intro x y
    rw [hpow]
    exact (by decide : ∀ u v : ZMod 2, u*(1+u*v)+v=0 → u=0 ∧ v=0) x y
  have hc := congrArg (Int.castRingHom (ZMod 2)) ht
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hzero : (a : ZMod 2)*(1+(a : ZMod 2)*r)^(n+1)+r = 0 := by
    simpa [htwo] using hc.symm
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp (hz _ _ hzero).1,
         (ZMod.intCast_zmod_eq_zero_iff_dvd r 2).mp (hz _ _ hzero).2⟩

/-- Raising the conductor preserves the Pell identity and the scaled size
cutoff. The adjacent-square bounds identify the new integer part. -/
theorem conductor_rescale (h p m t f u : ℤ) (hh : 0 < h) (hf : 0 < f)
    (hm : m = t^2 + f^4) (hclose : h*f^4 ≤ 2*t)
    (hpell : u^2 + 1 = m*(h*p)^2) (hsize : h^4*u^3 < (h*p)^4) :
    u^2 + 1 = (h^2*m)*p^2 ∧
    h^2*m = (h*t)^2 + h^2*f^4 ∧
    (h*t)^2 < h^2*m ∧ h^2*m < (h*t+1)^2 ∧ u^3 < p^4 := by
  have hgap := mul_le_mul_of_nonneg_left hclose hh.le
  have hpos : 0 < h^2*f^4 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      u^2 + 1 = m*(h*p)^2 := hpell
      _ = (h^2*m)*p^2 := by ring
  · rw [hm]; ring
  · rw [hm]; nlinarith only [hpos]
  · rw [hm]; nlinarith only [hgap]
  · by_contra! hcontra
    have hrev := mul_le_mul_of_nonneg_left hcontra (pow_pos hh 4).le
    nlinarith only [hrev, hsize]

end PellTowerCenters

#print axioms PellTowerCenters.center_dvd
#print axioms PellTowerCenters.scaled_center_lt
#print axioms PellTowerCenters.force_center
#print axioms PellTowerCenters.center_even
#print axioms PellTowerCenters.conductor_rescale
