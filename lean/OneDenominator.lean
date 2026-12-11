import TwoNorms

/-!
A denominator criterion on the quadratic twists D y² = x(x²−6x+1).
Use x = A/t² and y = k/t³. Neither D nor the numerator needs factoring.
-/

namespace OneDenominator

open UniqueFactorizationMonoid TwoNorms

structure Chart (A t G D k : ℕ) : Prop where
  positive : 0 < t
  outer : t^2 < A
  parity : A%2 ≠ t%2
  reduced : A.Coprime t
  g_pos : 0 < G
  eqn : G+6*A*t^2 = A^2+(t^2)^2
  twist : A*G = D*k^2

def Criterion : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ A t G D k : ℕ, Chart A t G D k →
      (A:ℝ) ≤ K * D * ((radical t : ℕ) : ℝ)^2 * (A:ℝ)^ε

def left (A t G : ℕ) : ℕ := (A+t^2)^2*G
def right (A t : ℕ) : ℕ := 16*A^2*t^4
def height (A t : ℕ) : ℕ := (A-t^2)^4
def prod (A t G : ℕ) := left A t G*right A t*height A t

variable {A t G D k : ℕ}

theorem Chart.a_pos (h : Chart A t G D k) : 0 < A := lt_of_le_of_lt (by omega) h.outer

theorem Chart.g_bound (h : Chart A t G D k) : G ≤ A^2 := by
  nlinarith [h.eqn,Nat.mul_le_mul_right (t^2) h.outer.le]

theorem Chart.height_bound (h : Chart A t G D k) : A^4 ≤ 16*height A t := by
  have H : 2*t^2 ≤ A := by
    by_contra! hle
    nlinarith [h.eqn,h.g_pos,Nat.mul_le_mul_right A hle.le,
      Nat.mul_le_mul_right (t^2) h.outer.le]
  calc
    _ ≤ (2*(A-t^2))^4 := Nat.pow_le_pow_left (by omega) 4
    _ = _ := by unfold height; ring

theorem Chart.identity (h : Chart A t G D k) : left A t G + right A t = height A t := by
  unfold left right height
  zify [h.outer.le]
  have H := h.eqn
  zify at H
  linear_combination ((A:ℤ)+t^2)^2 * H

theorem Chart.primitive (h : Chart A t G D k) : (left A t G).Coprime (right A t) := by
  have hdiff : A-t^2+t^2 = A := Nat.sub_add_cancel h.outer.le
  have hcop := h.reduced.pow_right 2
  have hcw : (A-t^2).Coprime (t^2) := Nat.coprime_add_self_left.mp (hdiff.symm ▸ hcop)
  have hcA : (A-t^2).Coprime A := by
    simpa only [hdiff] using Nat.coprime_self_add_right.mpr hcw
  have hc2 : (A-t^2).Coprime 2 := by
    have H : t^2%2 = t%2 := by
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one t with e|e <;> rw [e]
    rw [Nat.coprime_two_right,Nat.odd_iff]
    have := h.parity
    omega
  rw [← Nat.coprime_add_self_left,h.identity]
  unfold height right
  have H : (A-t^2).Coprime 16 := hc2.pow_right 4
  exact ((H.mul_right (hcA.pow_right 2)).mul_right
    (by simpa only [← pow_mul] using hcw.pow_right 2)).pow_left 4

private theorem radmul (m n : ℕ) : radical (m*n) ≤ radical m * radical n :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

theorem Chart.charge (h : Chart A t G D k) :
    (radical (prod A t G))^2 ≤ 4*(radical t)^2*D*A^7 := by
  have ha := h.a_pos
  have ht := h.positive
  have hg := h.g_pos
  have hh : 0 < A-t^2 := Nat.sub_pos_of_lt h.outer
  have hz : 0 < D*k^2 := h.twist ▸ (show 0 < A*G by positivity)
  have hd : D ≠ 0 := by intro e; simp [e] at hz
  have hk : k ≠ 0 := by intro e; simp [e] at hz
  have hf : radical (A*G) ≤ D*k := by
    rw [h.twist]
    apply (radmul ..).trans
    rw [radical_pow _ (by decide : 2 ≠ 0)]
    exact Nat.mul_le_mul (Nat.radical_le_self_iff.mpr hd) (Nat.radical_le_self_iff.mpr hk)
  let s := 2*t*((A+t^2)*(A-t^2))*(A*G)
  have hr : radical (prod A t G) ≤ radical s := by
    have H : prod A t G ∣ s^4 := by
      refine ⟨(A+t^2)^2*A^2*G^3,?_⟩
      unfold prod left right height
      dsimp [s]
      ring
    have hp : 0 < s := by dsimp [s]; positivity
    have hs := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical H (by positivity))
    rwa [radical_pow _ (by decide : 4 ≠ 0)] at hs
  have hpair : radical ((A+t^2)*(A-t^2)) ≤ A^2 := by
    apply (Nat.radical_le_self_iff.mpr (by positivity)).trans
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
  have hmain : radical (prod A t G) ≤ 2*radical t*A^2*(D*k) := by
    have h2 : radical 2 ≤ (2:ℕ) := Nat.radical_le_self_iff.mpr (by decide)
    apply hr.trans
    unfold s
    exact (radmul ..).trans (Nat.mul_le_mul
      ((radmul ..).trans (Nat.mul_le_mul ((radmul ..).trans (Nat.mul_le_mul_right _ h2)) hpair)) hf)
  calc
    _ ≤ (2*radical t*A^2*(D*k))^2 := Nat.pow_le_pow_left hmain _
    _ = 4*(radical t)^2*D*A^5*G := by
      rw [show (2*radical t*A^2*(D*k))^2 = 4*(radical t)^2*D*A^4*(D*k^2) by ring,← h.twist]
      ring
    _ ≤ 4*(radical t)^2*D*A^5*A^2 := Nat.mul_le_mul_left _ h.g_bound
    _ = _ := by ring

theorem Chart.radical_size (h : Chart A t G D k) : radical (prod A t G) ≤ A^12 := by
  have h1 : left A t G ≤ height A t := by rw [← h.identity]; omega
  have h2 : right A t ≤ height A t := by rw [← h.identity]; omega
  have h3 : height A t ≤ A^4 := Nat.pow_le_pow_left (Nat.sub_le ..) _
  have ha := h.a_pos
  have ht := h.positive
  have hg := h.g_pos
  have hh : 0 < A-t^2 := Nat.sub_pos_of_lt h.outer
  have hp : 0 < prod A t G := by unfold prod left right height; positivity
  calc
    _ ≤ prod A t G := Nat.radical_le_self_iff.mpr hp.ne'
    _ ≤ A^4*A^4*A^4 := Nat.mul_le_mul (Nat.mul_le_mul (h1.trans h3) (h2.trans h3)) h3
    _ = _ := by ring

theorem criterion_of_abc (habc : Iut.ClassicalABC) : Criterion := by
  intro ε he
  let δ := ε/24
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC⟩ := habc δ hd
  let L := max C 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨1024*L^2,by positivity,?_⟩
  intro A t G D k h
  have ha := h.a_pos
  have hA : 0 < (A:ℝ) := by exact_mod_cast ha
  have ht := h.positive
  have hg := h.g_pos
  let R := radical (prod A t G)
  have hR : 0 < (R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have hx : (height A t:ℝ) ≤ L*(R:ℝ)^(1+δ) := by
    have H := hC _ _ _ (by unfold left; positivity) (by unfold right; positivity)
      h.primitive h.identity
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hbound : (A:ℝ)^4 ≤ 16*L*R*(R:ℝ)^δ := by
    calc
      _ ≤ 16*(height A t:ℝ) := by exact_mod_cast h.height_bound
      _ ≤ 16*(L*(R:ℝ)^(1+δ)) := by gcongr
      _ = _ := by rw [Real.rpow_add hR,Real.rpow_one]; ring
  have hrc : (R:ℝ)^2 ≤ 4*((radical t : ℕ):ℝ)^2*D*(A:ℝ)^7 := by exact_mod_cast h.charge
  have hrs : ((R:ℝ)^δ)^2 ≤ (A:ℝ)^ε := by
    calc
      _ ≤ (((A:ℝ)^12)^δ)^2 := by
        have hrr : (R:ℝ) ≤ (A:ℝ)^12 := by exact_mod_cast h.radical_size
        gcongr
      _ = _ := by
        rw [← Real.rpow_natCast (((A:ℝ)^12)^δ) 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (A:ℝ) 12, ← Real.rpow_mul hA.le]
        congr 1
        dsimp [δ]
        ring
  apply le_of_mul_le_mul_right _ (pow_pos hA 7)
  calc
    (A:ℝ)*(A:ℝ)^7 = ((A:ℝ)^4)^2 := by ring
    _ ≤ (16*L*R*(R:ℝ)^δ)^2 := by gcongr
    _ = 256*L^2*(R:ℝ)^2*((R:ℝ)^δ)^2 := by ring
    _ ≤ 256*L^2*(4*((radical t : ℕ):ℝ)^2*D*(A:ℝ)^7)*(A:ℝ)^ε := by gcongr
    _ = _ := by ring

/-- A rational parametrization of the part where the quadratic factor is a square. -/
def disc (u v : ℕ) := ((u:ℤ)^4-2*(v:ℤ)^4).natAbs

theorem chart_of_factor {u v z D : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    (ho : u%2 = 1) (hz : pair u v = D*z^2) :
    Chart (pair u v) (u*v) ((disc u v)^2) D (z*disc u v) := by
  have hx : 0 < disc u v := by
    have H : u^4%2 = 1 := by rw [Nat.pow_mod,ho]
    unfold disc
    apply Int.natAbs_pos.mpr
    intro heq
    have : u^4=2*v^4 := by exact_mod_cast sub_eq_zero.mp heq
    omega
  have hcu := dvd_pow_self u (by decide : 2 ≠ 0)
  have hcv := dvd_pow_self v (by decide : 2 ≠ 0)
  have hfu : u.Coprime (sumSq u v) := (Nat.coprime_add_iff_right hcu).mpr (hc.pow_right 2)
  have hfv : v.Coprime (sumSq u v) := (Nat.coprime_add_iff_left hcv).mpr (hc.symm.pow_right 2)
  have hgu : u.Coprime (u^2+2*v^2) := (Nat.coprime_add_iff_right hcu).mpr
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).mul_right (hc.pow_right 2))
  have hgv : v.Coprime (u^2+2*v^2) :=
    (Nat.coprime_add_iff_left (dvd_mul_of_dvd_right hcv 2)).mpr (hc.symm.pow_right 2)
  refine ⟨by positivity,?_,?_,((hfu.mul_right hgu).mul_left (hfv.mul_right hgv)).symm,
    by positivity,?_,?_⟩
  · unfold pair sumSq
    have H : 0 < u^4+2*u^2*v^2+2*v^4 := by positivity
    linarith
  · unfold pair sumSq
    have h1 : u^2%2 = 1 := by rw [Nat.pow_mod,ho]
    have h2 : v^2%2 = v%2 := by
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one v with e|e <;> rw [e]
    rw [Nat.mul_mod,show (u^2+2*v^2)%2=1 by omega,Nat.mul_mod u v,ho]
    simp only [one_mul,mul_one,Nat.mod_mod]
    omega
  · unfold disc pair sumSq
    zify
    rw [sq_abs]
    ring
  · rw [hz]
    ring

theorem image {u v z : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    (ho : u%2 = 1) (hz : sumSq u v = z^2) :
    Chart (pair u v) (u*v) ((disc u v)^2) (u^2+2*v^2) (z*disc u v) :=
  chart_of_factor hu hv hc ho (by unfold pair; rw [hz]; ring)

theorem ordered_of_criterion (test : Criterion) : OrderedLegs := by
  intro ε he
  let δ := 2*ε/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,htest⟩ := test δ hd
  refine ⟨K+1,by positivity,?_⟩
  intro u v z hu hv hc ho _ heq
  have hf : 0 < sumSq u v := by unfold sumSq; positivity
  have hf' : 0 < (sumSq u v:ℝ) := by exact_mod_cast hf
  let D := u^2+2*v^2
  have hD : 0 < (D:ℝ) := by dsimp [D]; positivity
  have h3 : pair u v ≤ (sumSq u v)^3 := by
    have H : 2 ≤ sumSq u v := by
      unfold sumSq
      have hp : 0 < v^2 := by positivity
      have hq : 0 < u^2 := by positivity
      omega
    calc
      _ ≤ sumSq u v*(2*sumSq u v) := by
        unfold pair; apply Nat.mul_le_mul_left; unfold sumSq; omega
      _ ≤ sumSq u v*(sumSq u v*sumSq u v) := by gcongr
      _ = _ := by ring
  have hδ : (pair u v:ℝ)^δ ≤ ((sumSq u v:ℝ)^ε)^2 := by
    calc
      _ ≤ ((sumSq u v:ℝ)^3)^δ :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h3) hd.le
      _ = _ := by
        rw [← Real.rpow_natCast (sumSq u v:ℝ) 3, ← Real.rpow_mul hf'.le,
            ← Real.rpow_natCast ((sumSq u v:ℝ)^ε) 2, ← Real.rpow_mul hf'.le]
        congr 1
        dsimp [δ]
        ring
  have hk : K ≤ (K+1)^2 := by nlinarith
  have hs : (z:ℝ)^2 ≤ ((K+1)*((radical (u*v) : ℕ):ℝ)*(sumSq u v:ℝ)^ε)^2 := by
    apply le_of_mul_le_mul_right _ hD
    calc
      (z:ℝ)^2*(D:ℝ) = (pair u v:ℝ) := by unfold pair; rw [heq]; push_cast; dsimp [D]; push_cast; ring
      _ ≤ K*D*((radical (u*v) : ℕ):ℝ)^2*(pair u v:ℝ)^δ :=
        htest _ _ _ _ _ (image hu hv hc ho heq)
      _ ≤ (K+1)^2*D*((radical (u*v) : ℕ):ℝ)^2*((sumSq u v:ℝ)^ε)^2 := by gcongr
      _ = _ := by ring
  exact le_of_sq_le_sq hs (by positivity)

theorem integerABC_iff : Iut.ClassicalABC ↔ Criterion :=
  ⟨criterion_of_abc,fun h => abc_of_ordered (ordered_of_criterion h)⟩

#print axioms chart_of_factor
#print axioms image
#print axioms criterion_of_abc
#print axioms ordered_of_criterion
#print axioms integerABC_iff

end OneDenominator
