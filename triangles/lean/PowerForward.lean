import TriangleForward

/-!
# The cubic discriminant on every perfect power

The identity and coprimality lemma come from TriangleForward.
We remove exactly the common factor 4, obtain an explicit coprime
sum and keep the comparison constant independent of the exponent.
-/

namespace EisensteinPower

open TriangleForward (Q G Z)
open UniqueFactorizationMonoid

theorem radmul (m n : ℕ) :
    radical (m*n) ≤ radical m * radical n :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

theorem radmono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    radical m ≤ radical n :=
  Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical hmn hn.ne')

theorem even_product (a b : ℕ) : 2 ∣ G a b := by
  have aux : ∀ i j : ZMod 2, i*j*(i+j) = 0 := by decide
  exact (ZMod.natCast_eq_zero_iff ..).mp (by unfold G; push_cast; apply aux)

private theorem excludes_three {a b k n : ℕ} (hn : 2 ≤ n) (cop : a.Coprime b)
    (e : Q a b = k^n) : Nat.Coprime 3 k := by
  rw [Nat.prime_three.coprime_iff_not_dvd]
  intro hk
  have hd : 9 ∣ Q a b := by
    rw [e]
    exact dvd_trans (show 9 ∣ k^2 from by rw [pow_two]; exact Nat.mul_dvd_mul hk hk)
      (pow_dvd_pow _ hn)
  have h := (ZMod.natCast_eq_zero_iff ..).mpr hd
  unfold Q at h
  push_cast at h
  have aux : ∀ x y : ZMod 9, x^2+x*y+y^2=0 → 3*x=0 ∧ 3*y=0 := by decide
  obtain ⟨hl,hr⟩ := aux _ _ h
  have ha : 9 ∣ 3*a := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hl)
  have hb : 9 ∣ 3*b := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hr)
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
    (by omega : 3 ∣ a) (by omega : 3 ∣ b) cop

/-- Only the factor 4 needs to be removed from the discriminant identity. -/
theorem primitive_sum {a b k n : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (hab : a ≤ b)
    (cop : a.Coprime b) (e : Q a b = k^n) :
    ∃ g j : ℕ, G a b = 2*g ∧ Z a b = 2*j ∧
      0 < g ∧ 0 < j ∧ 27*g^2 + j^2 = (k^n)^3 ∧ (27*g^2).Coprime (j^2) := by
  have hk := excludes_three hn cop e
  have hab' : a < b := by
    refine lt_of_le_of_ne hab ?_
    rintro rfl
    have h3 : 3 ∣ k^n := by rw [← e]; exact ⟨a^2, by unfold Q; ring⟩
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hk)
      (Nat.prime_three.dvd_of_dvd_pow h3)
  have hb := lt_trans ha hab'
  have hg0 : 0 < G a b := by unfold G; positivity
  have hz0 : 0 < Z a b := by unfold Z; have := Nat.sub_pos_of_lt hab'; positivity
  obtain ⟨g,hg⟩ := even_product a b
  have hi := TriangleForward.identity hab
  rw [hg,e] at hi
  have hd : 2 ∣ (Z a b)^2 := by
    have h1 : 2 ∣ 27*(2*g)^2 := ⟨54*g^2, by ring⟩
    have h2 : 2 ∣ 4*(k^n)^3 := ⟨2*(k^n)^3, by ring⟩
    omega
  obtain ⟨j,hj⟩ := Nat.prime_two.dvd_of_dvd_pow hd
  rw [hj] at hi
  have hsum : 27*g^2+j^2 = (k^n)^3 := by linarith only [hi]
  refine ⟨g,j,hg,hj,by omega,by omega,hsum,?_⟩
  have hkg : k.Coprime g :=
    Nat.Coprime.of_dvd (by rw [e]; exact dvd_pow_self _ (by omega : n≠0))
      (by rw [hg]; exact Nat.dvd_mul_left ..) (TriangleForward.coprime cop)
  have hmk : (27*g^2).Coprime k := (hk.pow_left 3).mul_left (hkg.symm.pow_left 2)
  rw [← Nat.coprime_self_add_right, hsum]
  exact (hmk.pow_right n).pow_right 3

private theorem scale_trace {a b : ℕ} (hab : a ≤ b) :
    3*(a+b)^3 * Z a b ≤ 8*(Q a b)^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
  have he : 8*(Q a (a+t))^3 = 3*(a+(a+t))^3 * Z a (a+t) +
      (216*a^6+432*a^5*t+324*a^4*t^2+114*a^3*t^3+27*a^2*t^4+9*a*t^5+2*t^6) := by
    unfold Q Z
    rw [Nat.add_sub_cancel_left]
    ring
  rw [he]
  exact Nat.le_add_right _ _


private theorem ordered_forward {a b k n : ℕ} (hn : 2 ≤ n)
    (ha : 0 < a) (hab : a ≤ b) (cop : a.Coprime b) (e : Q a b = k^n) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r.Coprime s ∧ r+s = (k^n)^3 ∧
      (a+b)^3 * radical (r*s*(k^n)^3) ≤ 4*(k^n)^3 * k * radical (G a b) ∧
      (k^n)^3 ≤ (a+b)^6 := by
  obtain ⟨g,j,hg,hj,hg0,hj0,hs,hc⟩ := primitive_sum hn ha hab cop e
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,zero_pow (by omega : n ≠ 0)] at hs
    have := pow_pos hj0 2
    norm_num at hs
    omega
  have hrad : radical (27*g^2*j^2*(k^n)^3) ≤ 3 * radical (G a b) * j * k := by
    have h3 : radical (27:ℕ) ≤ 3 := by
      rw [show (27:ℕ) = 3^3 by decide, radical_pow _ (by decide : 3≠0)]
      exact Nat.radical_le_self_iff.mpr (by decide)
    have hg' := radmono (Nat.dvd_mul_left g 2) (by positivity)
    rw [← hg] at hg'
    calc
      _ ≤ radical (27*g^2*j^2) * radical ((k^n)^3) := radmul _ _
      _ ≤ radical (27*g^2) * radical (j^2) * radical ((k^n)^3) :=
        Nat.mul_le_mul_right _ (radmul _ _)
      _ ≤ radical 27 * radical (g^2) * radical (j^2) * radical ((k^n)^3) := by
        gcongr
        exact radmul _ _
      _ ≤ _ := by
        rw [radical_pow g (by decide : 2≠0), radical_pow j (by decide : 2≠0),
          radical_pow (k^n) (by decide : 3≠0), radical_pow k (by omega : n≠0)]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 hg')
          (Nat.radical_le_self_iff.mpr hj0.ne')) (Nat.radical_le_self_iff.mpr hk.ne')
  have hj' : 3*(a+b)^3 * j ≤ 4*(k^n)^3 := by
    have h := scale_trace hab
    rw [hj,e] at h
    linarith only [h]
  refine ⟨27*g^2,j^2,by positivity,by positivity,hc,hs,?_,?_⟩
  · calc
      _ ≤ (a+b)^3 * (3 * radical (G a b) * j * k) := Nat.mul_le_mul_left _ hrad
      _ = 3*(a+b)^3 * j * k * radical (G a b) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj')
  · have hb : k^n ≤ (a+b)^2 := by rw [← e]; unfold Q; nlinarith
    simpa only [← pow_mul] using Nat.pow_le_pow_left hb 3

/-- The factor 4 works for all exponents n ≥ 2. -/
theorem forward {a b k n : ℕ} (hn : 2 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) (e : Q a b = k^n) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r.Coprime s ∧ r+s = (k^n)^3 ∧
      (a+b)^3 * radical (r*s*(k^n)^3) ≤ 4*(k^n)^3 * k * radical (G a b) ∧
      (k^n)^3 ≤ (a+b)^6 := by
  rcases le_total a b with h | h
  · exact ordered_forward hn ha h cop e
  · have he : Q b a = k^n := by rw [← e]; unfold Q; ring
    simpa only [G,Nat.add_comm b a,Nat.mul_comm b a] using ordered_forward hn hb h cop.symm he

end EisensteinPower

#print axioms EisensteinPower.primitive_sum
#print axioms EisensteinPower.forward
