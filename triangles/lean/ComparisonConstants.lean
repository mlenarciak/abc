import TriangleComparisons

/-!
# A sharper discriminant comparison

In a primitive pair whose Eisenstein norm is a proper power,
the prime 3 already occurs in the product of the three entries.
The comparison retains rad(k), so that the estimate with k follows as well.
-/

namespace TriangleNote

open UniqueFactorizationMonoid
open TriangleForward (G Q Z)
open EisensteinPower (radmul radmono)

variable {a b k n g j : ℕ}

theorem three_in_product (hn : 2 ≤ n) (cop : a.Coprime b)
    (e : Q a b = k^n) : 3 ∣ G a b := by
  have hq : ¬3 ∣ Q a b := by
    intro h3
    rw [e] at h3
    have hk := Nat.prime_three.dvd_of_dvd_pow h3
    have h9 : 9 ∣ Q a b := by
      rw [e]
      exact dvd_trans (show 9 ∣ k^2 by rw [pow_two]; exact Nat.mul_dvd_mul hk hk)
        (pow_dvd_pow _ hn)
    have h := (ZMod.natCast_eq_zero_iff ..).mpr h9
    unfold Q at h
    push_cast at h
    have aux : ∀ x y : ZMod 9, x^2+x*y+y^2=0 → 3*x=0 ∧ 3*y=0 := by decide
    obtain ⟨hl,hr⟩ := aux _ _ h
    have ha : 9 ∣ 3*a := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hl)
    have hb : 9 ∣ 3*b := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hr)
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
      (by omega : 3 ∣ a) (by omega : 3 ∣ b) cop
  have aux : ∀ x y : ZMod 3, x^2+x*y+y^2≠0 → x*y*(x+y)=0 := by decide
  apply (ZMod.natCast_eq_zero_iff ..).mp
  unfold G
  push_cast
  apply aux
  simpa only [Q,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using
    (mt (ZMod.natCast_eq_zero_iff ..).mp hq : (Q a b : ZMod 3) ≠ 0)

/-- Clearing the factor 27 costs no additional prime. -/
theorem radical_sum (hn : 2 ≤ n) (cop : a.Coprime b) (e : Q a b = k^n)
    (hg : G a b = 2*g) (hg0 : 0 < g) (hj0 : 0 < j) :
    radical (27*g^2*j^2*(k^n)^3) ≤ radical (G a b) * j * radical k := by
  have ht : 27 ∣ G a b ^ 3 := pow_dvd_pow_of_dvd (three_in_product hn cop e) 3
  have hd : g ∣ G a b := by rw [hg]; exact Nat.dvd_mul_left ..
  have hd' : 27*g^2 ∣ G a b ^ 5 := by
    rw [show (5:ℕ) = 3+2 by decide,pow_add]
    exact Nat.mul_dvd_mul ht (pow_dvd_pow_of_dvd hd 2)
  have he : radical (27*g^2) ≤ radical (G a b) := by
    have := radmono hd' (by rw [hg]; positivity)
    rwa [radical_pow _ (by decide : 5≠0)] at this
  calc
    _ ≤ radical (27*g^2*j^2) * radical ((k^n)^3) := radmul _ _
    _ ≤ radical (27*g^2) * radical (j^2) * radical ((k^n)^3) :=
      Nat.mul_le_mul_right _ (radmul _ _)
    _ ≤ _ := by
      rw [radical_pow j (by decide : 2≠0),radical_pow (k^n) (by decide : 3≠0),
        radical_pow k (by omega : n≠0)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul he (Nat.radical_le_self_iff.mpr hj0.ne'))

private theorem trace_bound (hab : a ≤ b) :
    3*(a+b)^3 * Z a b ≤ 8*(Q a b)^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
  have he : 8*(Q a (a+t))^3 = 3*(a+(a+t))^3 * Z a (a+t) +
      (216*a^6+432*a^5*t+324*a^4*t^2+114*a^3*t^3+27*a^2*t^4+9*a*t^5+2*t^6) := by
    unfold Q Z
    rw [Nat.add_sub_cancel_left]
    ring
  rw [he]
  exact Nat.le_add_right _ _

theorem power_sum (hn : 2 ≤ n) (ha : 0 < a) (hab : a ≤ b)
    (cop : a.Coprime b) (e : Q a b = k^n) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r.Coprime s ∧ r+s = (k^n)^3 ∧
      3*(a+b)^3 * radical (r*s*(k^n)^3) ≤ 4*(k^n)^3 * radical k * radical (G a b) ∧
      (k^n)^3 ≤ (a+b)^6 := by
  obtain ⟨g,j,hg,hj,hg0,hj0,hs,hc⟩ := EisensteinPower.primitive_sum hn ha hab cop e
  have hr := radical_sum hn cop e hg hg0 hj0
  have ht := trace_bound hab
  rw [hj,e] at ht
  have hu : 3*(a+b)^3*j ≤ 4*(k^n)^3 := by linarith only [ht]
  refine ⟨27*g^2,j^2,by positivity,by positivity,hc,hs,?_,?_⟩
  · calc
      _ ≤ 3*(a+b)^3 * (radical (G a b) * j * radical k) := Nat.mul_le_mul_left _ hr
      _ = 3*(a+b)^3*j * radical k * radical (G a b) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
  · have hq : Q a b ≤ (a+b)^2 := by unfold Q; nlinarith
    rw [← e,show (6:ℕ) = 2*3 by decide,pow_mul]
    exact Nat.pow_le_pow_left hq _

theorem triangle_sum (ha : 0 < a) (hab : a ≤ b) (cop : a.Coprime b) (e : Q a b = k^2) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r.Coprime s ∧ r+s = k^6 ∧
      radical (r*s*k^6) ≤ k^4 * radical (G a b) ∧
      3*(a+b)^2 * radical (r*s*k^6) ≤ 4*k^6 * radical (G a b) := by
  obtain ⟨g,j,hg,_,hg0,hj0,hs,hc⟩ := TriangleArticle.primitive_sum ha hab cop e
  have hr := radical_sum (by decide : 2 ≤ 2) cop e hg hg0 hj0
  rw [← pow_mul] at hr
  have hj : j ≤ k^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul,show (3:ℕ)*2=6 by decide,← hs]
    exact Nat.le_add_left _ _
  have hk : 0 < k := by
    have := pow_pos hj0 2
    by_contra! h
    rw [show k=0 by omega] at hs
    norm_num at hs
    omega
  have h : radical (27*g^2*j^2*k^6) ≤ k^4*radical (G a b) := by
    calc
      _ ≤ radical (G a b)*j*radical k := hr
      _ ≤ radical (G a b)*k^3*k := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hj) (Nat.radical_le_self_iff.mpr hk.ne')
      _ = _ := by ring
  have hh : 3*(a+b)^2 ≤ 4*k^2 := by
    rw [← e]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
    unfold Q
    nlinarith
  refine ⟨27*g^2,j^2,by positivity,by positivity,hc,hs,h,?_⟩
  exact (Nat.mul_le_mul hh h).trans_eq (by ring)

private theorem accept_power {x r ε : ℝ} (hx : 0 < x) (hr : 0 < r)
    (he : 0 < ε) (h : x^6 ≤ (x^4 * r)^(1+ε/(3+2*ε))) :
    x^2 ≤ r^(1+ε) := by
  let t := (3+2*ε)/3
  have ht : 0 < t := by unfold t; positivity
  have he' : (1+ε/(3+2*ε))*t=1+ε := by
    unfold t
    field_simp
    ring
  have hp := Real.rpow_le_rpow (by positivity) h ht.le
  rw [← Real.rpow_mul (by positivity),he',Real.mul_rpow (by positivity) hr.le,
    ← Real.rpow_natCast_mul hx.le,← Real.rpow_natCast_mul hx.le,
    show (6:ℕ)*t=(4:ℕ)*(1+ε)+(2:ℕ) by unfold t; push_cast; ring,
    Real.rpow_add hx,Real.rpow_natCast] at hp
  exact le_of_mul_le_mul_left hp (Real.rpow_pos_of_pos hx _)

/-- A transfer for any threshold T. The estimate for ordinary sums is a hypothesis. -/
theorem threshold {T ε : ℝ} (he : 0 < ε)
    (input : ∀ r s c : ℕ, 0 < r → 0 < s → r.Coprime s → r+s=c →
      (c:ℝ) ≤ max T (((radical (r*s*c) : ℕ) : ℝ)^(1+ε/(3+2*ε))))
    (ha : 0 < a) (hab : a ≤ b) (cop : a.Coprime b) (e : Q a b = k^2) :
    ((a+b:ℕ):ℝ)^2 ≤ (4/3)*max (T^((1:ℝ)/3)) (((radical (G a b):ℕ):ℝ)^(1+ε)) := by
  obtain ⟨r,s,hr,hs,hc,heq,hrad,_⟩ := triangle_sum ha hab cop e
  have hk : (0:ℝ) < k := by
    have hl : 0 < k := by
      by_contra! h
      rw [show k=0 by omega] at heq
      norm_num at heq
      omega
    exact_mod_cast hl
  have hk' : 3*(a+b)^2 ≤ 4*k^2 := by
    rw [← e]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
    unfold Q
    nlinarith
  have hW : 3*((a+b:ℕ):ℝ)^2 ≤ 4*(k:ℝ)^2 := by exact_mod_cast hk'
  refine le_trans (show ((a+b:ℕ):ℝ)^2 ≤ 4/3*(k:ℝ)^2 by linarith only [hW])
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hm := input r s (k^6) hr hs hc heq
  rw [Nat.cast_pow] at hm
  rcases le_max_iff.mp hm with ht|ht
  · apply le_max_of_le_left
    have hl := Real.rpow_le_rpow (by positivity) ht (show (0:ℝ) ≤ 1/3 by norm_num)
    rwa [← Real.rpow_natCast_mul hk.le,
      show (6:ℕ)*((1:ℝ)/3)=(2:ℕ) by norm_num,Real.rpow_natCast] at hl
  · apply le_max_of_le_right
    have hp : (0:ℝ) < (radical (G a b):ℕ) := by exact_mod_cast Nat.radical_pos _
    exact accept_power hk hp he (ht.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrad) (by positivity)))

end TriangleNote

#print axioms TriangleNote.three_in_product
#print axioms TriangleNote.power_sum
#print axioms TriangleNote.triangle_sum
#print axioms TriangleNote.threshold
