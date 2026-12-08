import SplitABC

namespace ABCFanout.FareyStar
open UniqueFactorizationMonoid
open ABCFanout.SplitSextic

noncomputable def radAdd (a b : ℕ) := radical (a*b*(a+b))

theorem radAdd_eq {a b : ℕ} (cp : a.Coprime b) :
    radAdd a b=radical a * radical b * radical (a+b) := by
  have ac : a.Coprime (a+b) := by simpa using cp
  have bc : b.Coprime (a+b) := by simpa using cp.symm
  unfold radAdd
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (ac.mul_left bc)),
    radical_mul (Nat.coprime_iff_isRelPrime.mp cp)]

/-- Product of the radicals of the three additions sharing two entries with the center. -/
noncomputable def neighborRad (v t : ℕ) :=
  radAdd v t * radAdd v (2*v+t) * radAdd (v+t) (2*v+t)

theorem star_factorization {v t : ℕ} (cp : v.Coprime t) :
    neighborRad v t = radical (source v t)^2 *
      (radical t * radical (3*v+t) * radical (3*v+2*t)) := by
  have xy : v.Coprime (v+t) := by simpa using cp
  have c : v+(v+t)=2*v+t := by omega
  have xc : v.Coprime (2*v+t) := by rw [←c]; simpa using xy
  have yc : (v+t).Coprime (2*v+t) := by rw [←c]; simpa using xy.symm
  have eq : radical (source v t) = radical v * radical (v+t)*radical (2*v+t) := by
    simpa [radAdd,source,c] using radAdd_eq xy
  unfold neighborRad
  rw [eq,radAdd_eq cp,radAdd_eq xc,radAdd_eq yc,show v+(2*v+t)=3*v+t by omega,
    show (v+t)+(2*v+t)=3*v+2*t by omega]
  ring

theorem star_caps {v t : ℕ} (hv : 0<v) (ht : 0<t) (cp : v.Coprime t) :
    radical (source v t)*radical (form v t) ≤ neighborRad v t ∧
    neighborRad v t ≤ 2*(2*v+t)^3*radical (source v t)^2 := by
  let R := radical (source v t)
  let A := radical t * radical (3*v+t) * radical (3*v+2*t)
  have f : neighborRad v t=R^2*A := star_factorization cp
  have ap : 0<A := Nat.mul_pos (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) (Nat.radical_pos _)
  have hp : radical (partner v t) ∣ A :=
    radical_mul_dvd.trans (mul_dvd_mul_right radical_mul_dvd _)
  have hfr : radical (form v t) ≤ R*A := by
    rw [split]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) ap)
      (radical_mul_dvd.trans (mul_dvd_mul_left _ hp))
  have ha : A ≤ partner v t := by
    dsimp [A,partner]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.radical_le_self_iff.mpr ht.ne')
      (Nat.radical_le_self_iff.mpr (by positivity))) (Nat.radical_le_self_iff.mpr (by positivity))
  have hpCap : partner v t ≤ 2*(2*v+t)^3 := by unfold partner; ring_nf; omega
  rw [f]
  constructor
  · calc
      _ ≤ R*(R*A) := Nat.mul_le_mul_left _ hfr
      _ = _ := by ring
  · calc
      _ ≤ R^2*(2*(2*v+t)^3) := Nat.mul_le_mul_left _ (ha.trans hpCap)
      _ = _ := by ring

noncomputable section

def LogStar : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ L : ℝ, ∀ v t : ℕ, 0<v → 0<t → v.Coprime t →
    5*Real.log (2*v+t:ℕ) ≤ Real.log (neighborRad v t) + ε*Real.log (2*v+t:ℕ) + L

private theorem rad_pos (v t : ℕ) : 0<((neighborRad v t):ℝ) := by
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) (Nat.radical_pos _)

theorem integerABC_iff_logStar : Iut.ClassicalABCInt ↔ LogStar := by
  constructor
  · intro H ε he
    have HN := Iut.classicalABC_iff_int.mpr H
    obtain ⟨L,hL⟩ := classicalABC_iff_log.mp HN (ε/2) (by linarith)
    obtain ⟨M,hM⟩ := integerABC_iff_logSextic.mp H (ε/2) (by linarith)
    refine ⟨L+M,fun v t hv ht cp => ?_⟩
    let c := 2*v+t
    have plus : v+(v+t)=c := by dsimp [c]; omega
    have h := hL v (v+t) c hv (by positivity) (by simpa using cp) plus
    have hl := hM v t hv ht cp
    have d := Real.log_le_log (mul_pos (show 0<((radical (source v t):ℕ):ℝ) by exact_mod_cast Nat.radical_pos _)
      (show 0<((radical (form v t):ℕ):ℝ) by exact_mod_cast Nat.radical_pos _))
      (show ((radical (source v t):ℕ):ℝ)*(radical (form v t):ℕ) ≤ neighborRad v t by exact_mod_cast (star_caps hv ht cp).1)
    rw [Real.log_mul (by exact_mod_cast (Nat.radical_pos _).ne') (by exact_mod_cast (Nat.radical_pos _).ne')] at d
    change Real.log c ≤ Real.log (radical (source v t):ℕ)+_+_ at h
    change 4*Real.log c ≤ _ + ε/2*Real.log c+_ at hl
    change 5*Real.log c ≤ _ + ε*Real.log c+_
    linarith only [h,hl,d]
  · intro H
    apply Iut.classicalABC_iff_int.mp
    apply classicalABC_iff_log.mpr
    intro ε he
    obtain ⟨L,hL⟩ := H (2*ε) (by linarith)
    refine ⟨max ((L+Real.log 2)/2) (Real.log 2),fun a b c ha hb cp hs => ?_⟩
    suffices ordered : ∀ x y : ℕ, 0<x → x≤y → x.Coprime y → x+y=c →
        Real.log c ≤ Real.log (radical (x*y*c):ℕ) + ε*Real.log c + max ((L+Real.log 2)/2) (Real.log 2) by
      rcases le_total a b with h|h
      · exact ordered a b ha h cp hs
      · simpa only [Nat.mul_comm b a] using ordered b a hb h cp.symm (by omega)
    intro x y hx le xy eqc
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    by_cases zero : t=0
    · subst t
      simp only [Nat.add_zero] at xy eqc ⊢
      have h1 : x=1 := by simpa using xy
      subst x
      norm_num at eqc
      rw [←eqc]
      norm_num only [Nat.cast_ofNat]
      have hr := Real.log_nonneg (show (1:ℝ)≤((radical (1*1*2):ℕ):ℝ) by exact_mod_cast Nat.radical_pos _)
      linarith only [hr,mul_nonneg he.le (Real.log_nonneg (by norm_num : (1:ℝ)≤2)),
        le_max_right ((L+Real.log 2)/2) (Real.log 2)]
    have ht := Nat.pos_of_ne_zero zero
    have cp : x.Coprime t := by simpa using xy
    have cc : 2*x+t=c := by omega
    have key := hL x t hx ht cp
    rw [cc] at key
    let r := radical (x*(x+t)*c)
    have cap := (star_caps hx ht cp).2
    unfold source at cap
    rw [cc] at cap
    have hr : 0<(r:ℝ) := by exact_mod_cast Nat.radical_pos _
    have hc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
    have q := Real.log_le_log (rad_pos x t)
      (show (neighborRad x t:ℝ) ≤ 2*(c:ℝ)^3*(r:ℝ)^2 by exact_mod_cast cap)
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hr.ne'),Real.log_pow,
      Real.log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ hc.ne'),Real.log_pow] at q
    norm_num only [Nat.cast_ofNat] at q
    change Real.log c ≤ Real.log r+_+_
    linarith only [key,q,le_max_left ((L+Real.log 2)/2) (Real.log 2)]

def heightProduct (v t : ℕ) := (v+t)*(3*v+t)*(3*v+2*t)
noncomputable def defectProduct (v t : ℕ) : ℝ := (heightProduct v t:ℝ)/neighborRad v t

noncomputable def defect (a b : ℕ) : ℝ := ((a+b:ℕ):ℝ)/radAdd a b

theorem actual_neighbors (v t : ℕ) : defectProduct v t =
    defect v t * defect v (2*v+t) * defect (v+t) (2*v+t) := by
  unfold defectProduct defect heightProduct neighborRad
  rw [show v+(2*v+t)=3*v+t by omega,show v+t+(2*v+t)=3*v+2*t by omega]
  push_cast
  ring

#print axioms actual_neighbors

def NeighborABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ v t : ℕ, 0<v → 0<t → v.Coprime t →
    defectProduct v t ≤ B*((2*v+t:ℕ):ℝ)^(-2+ε)

private theorem log_product {v t : ℕ} (hv : 0<v) (ht : 0<t) :
    let c := Real.log (2*v+t:ℕ)
    let p := Real.log (defectProduct v t)
    3*c-Real.log (neighborRad v t) ≤ p ∧ p ≤ 3*c-Real.log (neighborRad v t)+Real.log 4 := by
  let c := 2*v+t
  have hc : 0<(c:ℝ) := by dsimp [c]; positivity
  have hp : 0<((heightProduct v t):ℝ) := by unfold heightProduct; positivity
  have lo : c^3≤heightProduct v t := by dsimp [c,heightProduct]; ring_nf; omega
  have hi : heightProduct v t≤4*c^3 := by dsimp [c,heightProduct]; ring_nf; omega
  have a := Real.log_le_log (pow_pos hc 3) (show (c:ℝ)^3≤heightProduct v t by exact_mod_cast lo)
  have b := Real.log_le_log hp (show (heightProduct v t:ℝ)≤4*(c:ℝ)^3 by exact_mod_cast hi)
  rw [Real.log_pow] at a
  rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (pow_ne_zero _ hc.ne'),Real.log_pow] at b
  simp only [defectProduct,Real.log_div hp.ne' (rad_pos v t).ne']
  norm_num only [Nat.cast_ofNat] at a b
  change _ ≤ _ ∧ _ ≤ 3*Real.log c-Real.log (neighborRad v t)+_
  constructor <;> linarith only [a,b]

theorem integerABC_iff_neighbors : Iut.ClassicalABCInt ↔ NeighborABC := by
  rw [integerABC_iff_logStar]
  constructor
  · intro H ε he
    obtain ⟨L,hL⟩ := H ε he
    refine ⟨Real.exp (L+Real.log 4),Real.exp_pos _,fun v t hv ht cp => ?_⟩
    have hc : 0<((2*v+t:ℕ):ℝ) := by positivity
    have hp : 0 < defectProduct v t := by unfold defectProduct heightProduct; positivity [rad_pos v t]
    apply (Real.log_le_log_iff hp (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hc _))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hc _).ne',Real.log_exp,Real.log_rpow hc]
    linarith only [(log_product hv ht).2,hL v t hv ht cp]
  · intro H ε he
    obtain ⟨B,hB,K⟩ := H ε he
    refine ⟨Real.log B,fun v t hv ht cp => ?_⟩
    have hc : 0<((2*v+t:ℕ):ℝ) := by positivity
    have hp : 0 < defectProduct v t := by unfold defectProduct heightProduct; positivity [rad_pos v t]
    have z := Real.log_le_log hp (K v t hv ht cp)
    rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hc _).ne',Real.log_rpow hc] at z
    linarith only [(log_product hv ht).1,z]

#print axioms integerABC_iff_neighbors
end

#print axioms star_factorization
#print axioms star_caps
end ABCFanout.FareyStar
