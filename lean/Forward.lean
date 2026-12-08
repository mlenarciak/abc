import PullbackRadical

namespace PullbackRadical
open UniqueFactorizationMonoid Iut

private theorem residue16 (x y : ZMod 16) (h : x^8+7*y^8=0) :
    x.val%2=0 ∧ y.val%2=0 := by
  revert x y
  decide +revert

private theorem residue49 (x y : ZMod 49) (h : x^8+7*y^8=0) :
    x.val%7=0 ∧ y.val%7=0 := by
  revert x y
  set_option maxRecDepth 10000 in decide +revert

private theorem good_lower {u v : ℕ} (hc : u.Coprime v) (hw : 0 < W u v) :
    W u v ≤ 56*good (W u v) := by
  let w := W u v
  have h16 : ¬16 ∣ w := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff w 16).mpr h
    dsimp [w,W] at hh
    push_cast at hh
    obtain ⟨hx,hy⟩ := residue16 _ _ hh
    simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] at hx hy
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)) hc
  have h49 : ¬49 ∣ w := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff w 49).mpr h
    dsimp [w,W] at hh
    push_cast at hh
    obtain ⟨hx,hy⟩ := residue49 _ _ hh
    simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 49)] at hx hy
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7)
      (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)) hc
  have h2 : w.factorization 2 ≤ 3 := by
    by_contra! h
    exact h16 ((Nat.prime_two.pow_dvd_iff_le_factorization (k:=4) hw.ne').mpr h)
  let t := ordCompl[2] w
  have ht : 0 < t := Nat.ordCompl_pos 2 hw.ne'
  have h7 : t.factorization 7 ≤ 1 := by
    by_contra! h
    have hd : 7^2 ∣ t := ((show Nat.Prime 7 by decide).pow_dvd_iff_le_factorization ht.ne').mpr h
    exact h49 (hd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd w 2)))
  have he := Nat.ordProj_mul_ordCompl_eq_self w 2
  have he' := Nat.ordProj_mul_ordCompl_eq_self t 7
  calc
    W u v = 2^(w.factorization 2)*(7^(t.factorization 7)*good w) := by
      change w = 2^_*(7^_*ordCompl[7] t)
      rw [he', he]
    _ ≤ 2^3*(7^1*good w) := by gcongr <;> omega
    _ = _ := by ring

private theorem square_times_rad {z n : ℕ} (hn : 0 < n) (hd : z^2 ∣ n) :
    z * radical n ≤ n := by
  obtain ⟨d,rfl⟩ := hd
  have hzd : 0 < z*d := by
    have hz : z ≠ 0 := by intro hh; simp [hh] at hn
    have hd : d ≠ 0 := by intro hh; simp [hh] at hn
    positivity
  have hh : z^2*d ∣ (z*d)^2 := ⟨d, by ring⟩
  have hr := Nat.le_of_dvd (Nat.radical_pos ((z*d)^2)) (radical_dvd_radical hh (by positivity))
  rw [radical_pow _ (by decide : 2 ≠ 0)] at hr
  calc
    _ ≤ z*(z*d) := Nat.mul_le_mul_left _ (hr.trans (Nat.radical_le_self_iff.mpr hzd.ne'))
    _ = _ := by ring

private theorem weight_budget {a c : ℕ} (ha : 0 < a) (hac : a < c) (hcp : a.Coprime c) :
    H a c*squarePart a c*radical (W (U a c) (V a c)) ≤ 448*W (U a c) (V a c) := by
  let w := W (U a c) (V a c)
  let B := good (W c a)
  have hc : 0 < c := by omega
  have hu : 0 < U a c := by
    have hh : scale a c * U a c = rawU a c := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hpos : 0 < rawU a c := by
      dsimp [rawU]; exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hac (by decide)))
    by_contra! h
    have hz : U a c = 0 := by omega
    rw [hz,mul_zero] at hh
    omega
  have hw : 0 < w := by dsimp [w,W]; positivity
  have hd := old_square_dvd ha hac hcp
  have hq : B^2 * FreshFactor.fresh B (good w) = good w := Nat.mul_div_cancel' hd
  have hS : (squarePart a c)^2 ∣ FreshFactor.fresh B (good w) := Nat.floorRoot_pow_dvd
  have hg : good w ∣ w := (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (ordCompl[2] w) 7)).trans
    (Nat.div_dvd_of_dvd (Nat.ordProj_dvd w 2))
  have hs : (B*squarePart a c)^2 ∣ w := by
    have hh := Nat.mul_dvd_mul_left (B^2) hS
    rw [hq] at hh
    rw [mul_pow]; exact hh.trans hg
  have hb : H a c ≤ 448*B := by
    have h1 := (estimates ha (Nat.sub_pos_of_lt hac) (Nat.add_sub_of_le hac.le)
      ((Nat.coprime_sub_self_right hac.le).mpr hcp)).2.1
    have h2 := good_lower hcp.symm (show 0 < W c a by dsimp [W]; positivity)
    change c^8+7*a^8 ≤ 56*B at h2
    omega
  calc
    _ ≤ (448*B)*squarePart a c*radical w := by gcongr
    _ = 448*((B*squarePart a c)*radical w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (square_times_rad hw hs)


private theorem radmul (x y : ℕ) : radical (x*y) ≤ radical x*radical y :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

/-- A height-loss abc estimate on the primitive weighted octic addition. -/
private theorem octic_abc (abc : Iut.ClassicalABC) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y →
      (W x y:ℝ) ≤ K*(radical (x*y):ℕ)*(radical (W x y):ℕ)*(W x y:ℝ)^(3*δ) := by
  obtain ⟨C,hC⟩ := abc δ hd
  let L := max 1 C
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨49*L,by positivity,?_⟩
  intro x y hx hy hxy
  let m := x^8
  let n := 7*y^8
  let g := m.gcd n
  let i := m/g
  let j := n/g
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hi : g*i=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hj : g*j=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hgi : 0 < i := Nat.div_pos (Nat.gcd_le_left n hm) hg
  have hgj : 0 < j := Nat.div_pos (Nat.gcd_le_right m hn) hg
  have hg7 : g ≤ 7 := by
    have hh := Nat.gcd_mul_right_dvd_mul_gcd m 7 (y^8)
    change g ∣ _ at hh
    rw [((hxy.pow_left 8).pow_right 8).gcd_eq_one, mul_one] at hh
    exact Nat.le_of_dvd (by decide) (hh.trans (Nat.gcd_dvd_right ..))
  let w := W x y
  have hw : w=m+n := rfl
  have hwpos : 0 < w := by omega
  have hwg : g*(i+j)=w := by rw [Nat.mul_add,hi,hj,hw]
  let d := radical (i*j*(i+j))
  let R := radical (x*y)
  let r := radical w
  have dd : i*j*(i+j) ∣ m*n*w := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul ⟨g,by rw [← hi,mul_comm]⟩ ⟨g,by rw [← hj,mul_comm]⟩)
    ⟨g,by rw [← hwg,mul_comm]⟩
  have hD : d ≤ 7*R*r := by
    have hh := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical dd (by positivity))
    have hmn : m*n=7*(x*y)^8 := by dsimp [m,n]; ring
    change d ≤ radical (m*n*w) at hh
    calc
      _ ≤ radical (m*n)*r := hh.trans (radmul ..)
      _ ≤ (7*R)*r := by
        apply Nat.mul_le_mul_right
        rw [hmn]
        apply (radmul ..).trans
        rw [radical_pow _ (by decide : 8 ≠ 0)]
        exact Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr (by decide))
  have hd3 : d ≤ w^3 := by
    have hij : i+j ≤ w := by rw [← hwg]; exact Nat.le_mul_of_pos_left _ hg
    calc
      d ≤ i*j*(i+j) := Nat.radical_le_self_iff.mpr (by positivity)
      _ ≤ w*w*w := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hij
      _ = _ := by ring
  have hab := hC i j (i+j) hgi hgj (Nat.coprime_div_gcd_div_gcd hg) rfl
  have hR : 0 ≤ (d:ℝ) := by positivity
  have hscale : (w:ℝ)=(g:ℝ)*((i+j:ℕ):ℝ) := by exact_mod_cast hwg.symm
  have hsplit : (d:ℝ)^(1+δ)=(d:ℝ)*(d:ℝ)^δ := by
    rw [Real.rpow_add (by exact_mod_cast Nat.radical_pos _)]; simp
  change (w:ℝ) ≤ (49*L)*(R:ℝ)*(r:ℝ)*(w:ℝ)^(3*δ)
  calc
    _ ≤ 7*(L*((d:ℝ)*(d:ℝ)^δ)) := by
      rw [hscale,← hsplit]
      apply mul_le_mul (by exact_mod_cast hg7) _ (by positivity) (by norm_num)
      exact hab.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hR _))
    _ ≤ 7*(L*((7*(R:ℝ)*r)*((w:ℝ)^3)^δ)) := by
      gcongr
      · exact_mod_cast hD
      · exact_mod_cast hd3
    _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; push_cast; ring

theorem firstStep_of_classicalABC (abc : Iut.ClassicalABC) : FirstStepCriterion := by
  intro η hη
  let δ := η/24
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,hest⟩ := octic_abc abc δ hd
  refine ⟨448*K*(8:ℝ)^(3*δ),?_⟩
  intro a c ha hac hcp
  let x := U a c
  let y := V a c
  have hc : 0 < c := by omega
  have hru : 0 < rawU a c := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hac (by decide)))
  have hrv : 0 < rawV a c := by dsimp [rawV]; positivity
  have hg : 0 < scale a c := Nat.gcd_pos_of_pos_left _ hru
  have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd hru (Nat.gcd_dvd_left ..)) hg
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd hrv (Nat.gcd_dvd_right ..)) hg
  have hab := hest x y hx hy (Nat.coprime_div_gcd_div_gcd hg)
  let w := W x y
  let R := radical (x*y)
  let r := radical w
  let h := H a c
  let s := squarePart a c
  have hw : 0 < w := by dsimp [w,W]; positivity
  have hh : w ≤ 8*h^8 := by
    have hx' := Nat.pow_le_pow_left (le_max_left x y) 8
    have hy' := Nat.pow_le_pow_left (le_max_right x y) 8
    change x^8+7*y^8 ≤ 8*(max x y)^8
    omega
  have hwa : (h:ℝ)*(s:ℝ)*(r:ℝ) ≤ 448*(w:ℝ) := by exact_mod_cast weight_budget ha hac hcp
  have hr : 0 < (r:ℝ) := by dsimp only [r]; exact_mod_cast Nat.radical_pos _
  change (s:ℝ)*(h:ℝ) ≤ _*(R:ℝ)*(h:ℝ)^η
  apply (mul_le_mul_iff_left₀ hr).mp
  calc
    _ = (h:ℝ)*s*r := by ring
    _ ≤ 448*(w:ℝ) := hwa
    _ ≤ 448*(K*(R:ℝ)*(r:ℝ)*(w:ℝ)^(3*δ)) := by gcongr
    _ ≤ 448*(K*(R:ℝ)*(r:ℝ)*(8*(h:ℝ)^8)^(3*δ)) := by
      gcongr
      exact_mod_cast hh
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by positivity)]
      norm_num1
      rw [show (8:ℝ)*(3*δ)=η by dsimp [δ]; ring]
      ring

theorem classicalABC_iff_firstStep : Iut.ClassicalABC ↔ FirstStepCriterion :=
  ⟨firstStep_of_classicalABC,classicalABC_of_firstStep⟩

end PullbackRadical

#print axioms PullbackRadical.firstStep_of_classicalABC
#print axioms PullbackRadical.classicalABC_iff_firstStep
