import SplitABC

namespace ABCFanout.SplitSextic
open UniqueFactorizationMonoid

noncomputable def excess (u : ℕ) := u/radical u

theorem interior_credit {v t : ℕ} (cp : v.Coprime t) :
    radical (v.gcd 2 * t.gcd 18) * radical (form v t) * excess (interior v t) =
      radical (v*t) * interior v t := by
  rw [←boundary_gcd cp]
  have F : form v t = (v*t)*interior v t := by unfold form interior; ring
  have P (a b : ℕ) : radical (a.gcd b)*radical (a*b)=radical a*radical b := by
    simpa only [Nat.radical_eq_prod_primeFactors] using
      Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul a b (fun q => q)
  rw [F,P,mul_assoc]
  unfold excess
  rw [Nat.mul_div_cancel' radical_dvd_self]

noncomputable section

def InteriorABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ v t : ℕ, 0<v → 0<t → v.Coprime t →
    (excess (interior v t):ℝ) ≤ B*(radical (v*t):ℕ)*((2*v+t:ℕ):ℝ)^ε

private theorem log_credit {v t : ℕ} (hv : 0<v) (ht : 0<t) (cp : v.Coprime t) :
    let A := Real.log (excess (interior v t):ℕ) - Real.log (radical (v*t):ℕ)
    let L := 4*Real.log (2*v+t:ℕ) - Real.log (radical (form v t):ℕ)
    L-Real.log 36 ≤ A ∧ A ≤ L+Real.log 2 := by
  let c := 2*v+t
  let u := interior v t
  let w := radical (v.gcd 2*t.gcd 18)
  let r := radical (form v t)
  let d := radical (v*t)
  let e := excess u
  have pp : 0<u := by dsimp [u,interior]; positivity
  have ep : 0<e := by
    dsimp [e,excess]
    exact Nat.div_pos (Nat.radical_le_self_iff.mpr pp.ne') (Nat.radical_pos _)
  have pos (n:ℕ) : 0<((radical n:ℕ):ℝ) := by exact_mod_cast Nat.radical_pos _
  have wr : 0<(w:ℝ) := pos _
  have rr : 0<(r:ℝ) := pos _
  have dr : 0<(d:ℝ) := pos _
  have er : 0<(e:ℝ) := by exact_mod_cast ep
  have ur : 0<(u:ℝ) := by exact_mod_cast pp
  have cr : 0<(c:ℝ) := by dsimp [c]; positivity
  have caps : w ≤ 36 := calc
    _ ≤ v.gcd 2*t.gcd 18 := Nat.radical_le_self_iff.mpr (by positivity)
    _ ≤ 2*18 := Nat.mul_le_mul (Nat.gcd_le_right _ (by decide)) (Nat.gcd_le_right _ (by decide))
    _ = _ := by decide
  have wu := Real.log_le_log wr (show (w:ℝ)≤36 by exact_mod_cast caps)
  have wl := Real.log_nonneg (show (1:ℝ)≤w by exact_mod_cast Nat.radical_pos _)
  have eq := congrArg Real.log (show (w:ℝ)*r*e=d*u by exact_mod_cast interior_credit cp)
  rw [Real.log_mul (mul_pos wr rr).ne' er.ne',Real.log_mul wr.ne' rr.ne',Real.log_mul dr.ne' ur.ne'] at eq
  have lower : c^4≤u := by dsimp [u,c,interior]; ring_nf; omega
  have upper : u≤2*c^4 := by dsimp [u,c,interior]; ring_nf; omega
  have lo := Real.log_le_log (pow_pos cr 4) (show (c:ℝ)^4≤u by exact_mod_cast lower)
  have hi := Real.log_le_log ur (show (u:ℝ)≤2*(c:ℝ)^4 by exact_mod_cast upper)
  rw [Real.log_pow] at lo
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ cr.ne'),Real.log_pow] at hi
  norm_num only [Nat.cast_ofNat] at lo hi
  change 4*Real.log c-Real.log r-Real.log 36 ≤ Real.log e-Real.log d ∧
    Real.log e-Real.log d ≤ 4*Real.log c-Real.log r+Real.log 2
  constructor <;> linarith only [wu,wl,eq,lo,hi]

theorem integerABC_iff_interior : Iut.ClassicalABCInt ↔ InteriorABC := by
  rw [integerABC_iff_logSextic]
  constructor
  · intro H ε he
    obtain ⟨L,hL⟩ := H ε he
    refine ⟨Real.exp (L+Real.log 2),Real.exp_pos _,fun v t hv ht cp => ?_⟩
    have hc : 0<((2*v+t:ℕ):ℝ) := by positivity
    have hd : 0<((radical (v*t):ℕ):ℝ) := by exact_mod_cast Nat.radical_pos _
    have hu : 0 < interior v t := by unfold interior; positivity
    have ep : 0<(excess (interior v t):ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.radical_le_self_iff.mpr hu.ne') (Nat.radical_pos _)
    apply (Real.log_le_log_iff ep (mul_pos (mul_pos (Real.exp_pos _) hd) (Real.rpow_pos_of_pos hc _))).mp
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hd).ne' (Real.rpow_pos_of_pos hc _).ne',
      Real.log_mul (Real.exp_pos _).ne' hd.ne',Real.log_exp,Real.log_rpow hc]
    linarith only [(log_credit hv ht cp).2,hL v t hv ht cp]
  · intro H ε he
    obtain ⟨B,hB,K⟩ := H ε he
    refine ⟨Real.log B+Real.log 36,fun v t hv ht cp => ?_⟩
    have hc : 0<((2*v+t:ℕ):ℝ) := by positivity
    have hd : 0<((radical (v*t):ℕ):ℝ) := by exact_mod_cast Nat.radical_pos _
    have hu : 0 < interior v t := by unfold interior; positivity
    have ep : 0<(excess (interior v t):ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.radical_le_self_iff.mpr hu.ne') (Nat.radical_pos _)
    have z := Real.log_le_log ep (K v t hv ht cp)
    rw [Real.log_mul (mul_pos hB hd).ne' (Real.rpow_pos_of_pos hc _).ne',
      Real.log_mul hB.ne' hd.ne',Real.log_rpow hc] at z
    linarith only [(log_credit hv ht cp).1,z]

theorem excess_conversion {v t : ℕ} (cp : v.Coprime t) :
    excess (form v t)*radical (v*t) =
      radical (v.gcd 2 * t.gcd 18)*(v*t)*excess (interior v t) := by
  let r := radical (form v t)
  apply Nat.eq_of_mul_eq_mul_left (show 0<r from Nat.radical_pos _)
  have f : r*excess (form v t)=form v t := Nat.mul_div_cancel' radical_dvd_self
  calc
    _ = (r*excess (form v t))*radical (v*t) := by ring
    _ = (v*t)*(radical (v*t)*interior v t) := by rw [f]; unfold form interior; ring
    _ = _ := by rw [←interior_credit cp]; dsimp [r]; ring

def ExcessABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ v t : ℕ, 0<v → 0<t → v.Coprime t →
    (excess (form v t):ℝ) ≤ B*(v*t:ℕ)*((2*v+t:ℕ):ℝ)^ε

theorem integerABC_iff_excess : Iut.ClassicalABCInt ↔ ExcessABC := by
  rw [integerABC_iff_interior]
  constructor
  · intro H ε he
    obtain ⟨B,hB,K⟩ := H ε he
    refine ⟨36*B,by positivity,fun v t hv ht cp => ?_⟩
    let h := radical (v.gcd 2*t.gcd 18)
    have bound : h ≤ 36 := calc
      _ ≤ v.gcd 2*t.gcd 18 := Nat.radical_le_self_iff.mpr (by positivity)
      _ ≤ 2*18 := Nat.mul_le_mul (Nat.gcd_le_right _ (by decide)) (Nat.gcd_le_right _ (by decide))
      _ = _ := by decide
    have d : 0<((radical (v*t):ℕ):ℝ) := by exact_mod_cast Nat.radical_pos _
    apply le_of_mul_le_mul_right (a := ((radical (v*t):ℕ):ℝ)) _ d
    calc
      _ = (h:ℝ)*(v*t:ℕ)*(excess (interior v t):ℝ) := by exact_mod_cast excess_conversion cp
      _ ≤ 36*(v*t:ℕ)*(B*(radical (v*t):ℕ)*((2*v+t:ℕ):ℝ)^ε) := by
        gcongr
        · exact_mod_cast bound
        · exact K v t hv ht cp
      _ = _ := by ring
  · intro H ε he
    obtain ⟨B,hB,K⟩ := H ε he
    refine ⟨B,hB,fun v t hv ht cp => ?_⟩
    let h := radical (v.gcd 2*t.gcd 18)
    have one : (1:ℝ) ≤ h := by exact_mod_cast Nat.radical_pos _
    have vt : 0<((v*t:ℕ):ℝ) := by positivity
    apply le_of_mul_le_mul_right (a := ((v*t:ℕ):ℝ)) _ vt
    calc
      _ ≤ (h:ℝ)*(v*t:ℕ)*(excess (interior v t):ℝ) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr one)
          (mul_nonneg vt.le (show 0≤(excess (interior v t):ℝ) by positivity))]
      _ = (excess (form v t):ℝ)*(radical (v*t):ℕ) := by exact_mod_cast (excess_conversion cp).symm
      _ ≤ (B*(v*t:ℕ)*((2*v+t:ℕ):ℝ)^ε)*(radical (v*t):ℕ) := by
        exact mul_le_mul_of_nonneg_right (K v t hv ht cp) (by positivity)
      _ = _ := by ring

#print axioms integerABC_iff_excess
#print axioms interior_credit
#print axioms integerABC_iff_interior
end
end ABCFanout.SplitSextic
