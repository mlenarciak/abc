import WeightedDefs

namespace WeightedABC
open UniqueFactorizationMonoid

private theorem radmul (a b : ℕ) : radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

private theorem rad_est {r s : ℕ} (hs : 0 < s) (h : s < r) :
    ((radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) ≤ 4 * (r:ℝ)^4 * W r s := by
  let T := (r-s)*(r+s)
  let V := r^2+s^2
  let F := r^4+s^4
  have hr : 0 < r := by omega
  have hsub : 0 < r-s := by omega
  have hT : 0<T := by dsimp [T]; positivity
  have hV : 0<V := by dsimp [V]; positivity
  have hF : 0<F := by dsimp [F]; positivity
  have eq : r^8-s^8=T*V*F := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
    dsimp [T,V,F]
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left (by omega) 8)]
    ring
  have hd : s^8*(r^8-s^8)*r^8 ∣ ((r*s*T)*V*F)^8 := by
    refine ⟨(T*V*F)^7,?_⟩
    rw [eq]; ring
  have hh := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical hd (by positivity))
  rw [radical_pow _ (by decide : 8 ≠ 0)] at hh
  have hJ : radical (r*s*T) = J r s := by unfold J T; congr 1;ring
  have hb : radical (s^8*(r^8-s^8)*r^8) ≤ J r s * V * radical F := calc
    _ ≤ _ := hh
    _ ≤ radical ((r*s*T)*V) * radical F := radmul ..
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      exact (radmul ..).trans (by rw [hJ];gcongr; exact Nat.radical_le_self_iff.mpr hV.ne')
  have hv : V ≤ 2*r^2 := by dsimp [V]; have := Nat.pow_le_pow_left h.le 2;omega
  have hf : F ≤ 4*r^4 := by dsimp [F]; have := Nat.pow_le_pow_left h.le 4;omega
  have ha : radical F ^ 2 ≤ 4*r^4*D r s :=
    (TriangleKernel.square_bound hF).trans (Nat.mul_le_mul_right _ hf)
  have hc : ((radical F:ℕ):ℝ)^2 ≤ 4*(r:ℝ)^4*(D r s:ℝ) := by exact_mod_cast ha
  have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ (D r s:ℝ) by positivity)
  have hroot : ((radical F:ℕ):ℝ) ≤ 2*(r:ℝ)^2*Real.sqrt (D r s) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ ≤ _ := hc
      _ = _ := by rw [mul_pow, hsqrt];ring
  calc
    _ ≤ (J r s:ℝ)*(V:ℝ)*(radical F:ℕ) := by exact_mod_cast hb
    _ ≤ (J r s:ℝ)*(2*(r:ℝ)^2)*(2*(r:ℝ)^2*Real.sqrt (D r s)) := by
      gcongr
      exact_mod_cast hv
    _ = _ := by unfold W;ring

theorem of_abc (abc : Iut.ClassicalABC) : Pointwise := by
  intro ε he
  let δ := ε/24
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC⟩ := abc δ hd
  let K := max C 1
  have hK : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨4*K,by positivity,?_⟩
  intro r s hh
  obtain ⟨hs,h,hcop,_⟩ := hh
  have hr : 0<r := by omega
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have h8 : s^8<r^8 := Nat.pow_lt_pow_left h (by decide)
  have ha : s^8 + (r^8-s^8) = r^8 := by omega
  have hcp : Nat.Coprime (s^8) (r^8-s^8) := by
    apply Nat.coprime_self_add_right.mp
    rw [ha]
    exact (hcop.symm.pow_left 8).pow_right 8
  let R := radical (s^8*(r^8-s^8)*r^8)
  have hab : (r:ℝ)^8 ≤ K*(R:ℝ)^(1+δ) := by
    have hh := hC _ _ _ (pow_pos hs _) (by omega) hcp ha
    push_cast at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hr24 : R ≤ r^24 := calc
    _ ≤ _ := Nat.radical_le_self_iff.mpr (by
      exact Nat.ne_of_gt (mul_pos (mul_pos (pow_pos hs _) (Nat.sub_pos_of_lt h8)) (pow_pos hr _)))
    _ ≤ r^8*r^8*r^8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h8.le (Nat.sub_le ..))
    _ = _ := by ring
  have hRD : (R:ℝ)^δ ≤ (r:ℝ)^ε := calc
    _ ≤ ((r:ℝ)^24)^δ := by apply Real.rpow_le_rpow (by positivity) _ hd.le; exact_mod_cast hr24
    _ = _ := by rw [← Real.rpow_natCast (r:ℝ) 24, ← Real.rpow_mul hr'.le]; congr 1;dsimp [δ];ring
  have hfin : (r:ℝ)^8 ≤ (4*K*W r s)*((r:ℝ)^4*(r:ℝ)^ε) := calc
    _ ≤ _ := hab
    _ = K*((R:ℝ)*(R:ℝ)^δ) := by rw [Real.rpow_add (by exact_mod_cast Nat.radical_pos _ : (0:ℝ)<(R:ℝ)),Real.rpow_one]
    _ ≤ K*((4*(r:ℝ)^4*W r s)*(r:ℝ)^ε) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (rad_est hs h) hRD (by positivity)
        (by unfold W; positivity)) hK.le
    _ = _ := by ring
  apply (le_of_mul_le_mul_right _ (by positivity : 0<(r:ℝ)^4*(r:ℝ)^ε))
  calc
    _ = (r:ℝ)^8 := by
      rw [← Real.rpow_natCast (r:ℝ) 4, ← Real.rpow_add hr', ← Real.rpow_add hr']
      norm_num [show (4:ℝ)-ε+(4+ε)=8 by ring]
    _ ≤ _ := hfin
end WeightedABC
#print axioms WeightedABC.of_abc
