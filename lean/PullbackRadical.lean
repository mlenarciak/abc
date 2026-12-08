import PowerPairs
import WeightedOctic
import NewtonOctic
import FreshFactor

namespace PullbackRadical
open UniqueFactorizationMonoid Iut

def rawU (a c : ℕ) := 7*(c^8-a^8)
def rawV (a c : ℕ) := 8*(a*c^7)
def scale (a c : ℕ) := (rawU a c).gcd (rawV a c)
def U (a c : ℕ) := rawU a c / scale a c
def V (a c : ℕ) := rawV a c / scale a c
def H (a c : ℕ) := max (U a c) (V a c)

theorem estimates {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hp : a.Coprime b) :
    c^8 ≤ 56*H a c ∧ H a c ≤ 8*c^8 ∧
    radical (U a c * V a c) ≤ 448*radical (a*b*c)*c^7 := by
  have hac : a < c := by omega
  have hc : 0 < c := by omega
  have hd : 0 < c^8-a^8 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hac (by decide))
  have hcp : a.Coprime c := by simpa [← hs] using hp
  have hga : scale a c * U a c = rawU a c := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hgb : scale a c * V a c = rawV a c := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hn := WeightedOctic.scaled_gcd hac.le hcp
  have hg : scale a c ≤ 56 := Nat.le_of_dvd (by decide) hn
  have hl := WeightedOctic.raw_height a c
  change c^8 ≤ max (rawU a c) (rawV a c) at hl
  have hgH : scale a c * H a c = max (rawU a c) (rawV a c) := by
    rw [H, mul_max, hga, hgb]
  refine ⟨hl.trans (hgH ▸ Nat.mul_le_mul_right (H a c) hg), ?_, ?_⟩
  · apply max_le
    · exact (Nat.div_le_self ..).trans (show rawU a c ≤ 8*c^8 by
        dsimp [rawU]; omega)
    · apply (Nat.div_le_self ..).trans
      simpa [rawV, pow_succ c 7, Nat.mul_comm c, Nat.mul_comm a] using
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (c^7) hac.le)
  · let M := 56*(a^8*(c^8-a^8)*c^8)
    have hm : 0 < M := by dsimp [M]; positivity
    have d1 : U a c * V a c ∣ rawU a c * rawV a c :=
      Nat.mul_dvd_mul ⟨_, by rw [← hga, mul_comm]⟩ ⟨_, by rw [← hgb, mul_comm]⟩
    have d2 : rawU a c * rawV a c ∣ M := ⟨a^7*c, by dsimp [rawU,rawV,M]; ring⟩
    have hrad := Nat.le_of_dvd (Nat.radical_pos M) (radical_dvd_radical (d1.trans d2) hm.ne')
    have hprod := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos 56) (Nat.radical_pos (a^8*(c^8-a^8)*c^8)))
      (radical_mul_dvd (a:= (56:ℕ)) (b:=a^8*(c^8-a^8)*c^8))
    have hpow := ABCFanout.PowerPairs.radical_bound hac ha (by decide : 0 < 8)
    rw [show c-a=b by omega] at hpow
    calc
      _ ≤ radical M := hrad
      _ ≤ _ := hprod
      _ ≤ 56 * (8*c^7*radical (a*b*c)) :=
        Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (by decide)) hpow
      _ = _ := by ring

def W (u v : ℕ) := u^8+7*v^8
def good (w : ℕ) := ordCompl[7] (ordCompl[2] w)
def squarePart (a c : ℕ) :=
  Nat.floorRoot 2 (FreshFactor.fresh (good (W c a)) (good (W (U a c) (V a c))))

theorem old_square_dvd {a c : ℕ} (ha : 0 < a) (hac : a < c) (hcp : a.Coprime c) :
    (good (W c a))^2 ∣ good (W (U a c) (V a c)) := by
  have hc : 0 < c := by omega
  have hn := WeightedOctic.scaled_gcd hac.le hcp
  have hga : scale a c * U a c = rawU a c := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hgb : scale a c * V a c = rawV a c := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hv : V a c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hgb
    have hpos : 0 < rawV a c := by dsimp [rawV]; positivity
    omega
  have gp (w : ℕ) (hw : w ≠ 0) : 0 < good w :=
    Nat.ordCompl_pos 7 (Nat.ordCompl_pos 2 hw).ne'
  have hold := gp (W c a) (by dsimp [W]; positivity)
  have hnew := gp (W (U a c) (V a c)) (by dsimp [W]; positivity)
  refine ⟨_, (FreshFactor.extract hold hnew ?_).2.1⟩
  intro p hp hdiv
  have he := hp.factorization_pos_of_dvd hold.ne' hdiv
  have factor (w : ℕ) : (good w).factorization = (w.factorization.erase 2).erase 7 := by
    unfold good
    rw [Nat.factorization_ordCompl (ordCompl[2] w) 7, Nat.factorization_ordCompl w 2]
  rw [factor] at he
  have h7 : p ≠ 7 := by rintro rfl; simp at he
  have h2 : p ≠ 2 := by rintro rfl; simp at he
  simp only [factor,Finsupp.erase_ne h7,Finsupp.erase_ne h2] at he ⊢
  have h14 : ¬p ∣ 14 := by
    change ¬p ∣ 2*7
    intro h
    rcases hp.dvd_mul.mp h with hh | hh
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hh)
    · exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hh)
  haveI : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.factorization_def _ hp,W] using
    (NewtonOctic.valuation ha hac hcp.symm h14
      (by_contra fun h => by dsimp only [W] at he; rw [Nat.factorization_eq_zero_of_not_dvd h] at he; omega)
      hn hga hgb)

theorem squarePart_pos {a c : ℕ} (ha : 0 < a) (hac : a < c) (hcp : a.Coprime c) :
    0 < squarePart a c := by
  have hd := old_square_dvd ha hac hcp
  have hv : V a c ≠ 0 := by
    intro hz
    have hh : scale a c * V a c = rawV a c := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    rw [hz,mul_zero] at hh
    have hc : 0<c := by omega
    have hpos : 0 < rawV a c := by dsimp [rawV]; positivity
    omega
  have hg (w : ℕ) (hw : w ≠ 0) : 0 < good w :=
    Nat.ordCompl_pos 7 (Nat.ordCompl_pos 2 hw).ne'
  apply Nat.pos_of_ne_zero
  apply Nat.floorRoot_ne_zero.mpr
  refine ⟨by decide, ?_⟩
  have hi := Nat.mul_div_cancel' hd
  have hp := hg (W (U a c) (V a c)) (by dsimp [W]; positivity)
  intro hz
  change _ / _ = 0 at hz
  rw [hz,mul_zero] at hi
  omega

def FirstStepCriterion : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ a c : ℕ, 0 < a → a < c → a.Coprime c →
    (squarePart a c : ℝ)*(H a c : ℝ) ≤
      K*(radical (U a c * V a c) : ℕ)*(H a c : ℝ)^η

theorem classicalABC_of_firstStep (test : FirstStepCriterion) : Iut.ClassicalABC := by
  intro ε hε
  let η := ε/(8*(1+ε))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K0,hsieve⟩ := test η hη
  let K := max 1 K0
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let M := 56*K*448*(8:ℝ)^η
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M^(1+ε), fun a b c ha hb hab hs => ?_⟩
  have hac : a < c := by omega
  have hcp : a.Coprime c := by simpa [← hs] using hab
  obtain ⟨hlo,hup,hrad⟩ := estimates ha hb hs hab
  let R : ℝ := (radical (a*b*c) : ℕ)
  let D : ℝ := (radical (U a c*V a c) : ℕ)
  let h : ℝ := H a c
  have hc : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hS : 1 ≤ (squarePart a c : ℝ) := by exact_mod_cast squarePart_pos ha hac hcp
  have hh1 : h ≤ K*D*h^η := calc
    h ≤ (squarePart a c:ℝ)*h := le_mul_of_one_le_left hh hS
    _ ≤ K0*D*h^η := hsieve a c ha hac hcp
    _ ≤ _ := by gcongr; exact le_max_right _ _
  have hmain : (c:ℝ)^8 ≤ M*R*(c:ℝ)^7*((c:ℝ)^8)^η := calc
    _ ≤ 56*h := by dsimp only [h]; exact_mod_cast hlo
    _ ≤ 56*(K*D*h^η) := by gcongr
    _ ≤ 56*(K*(448*R*(c:ℝ)^7)*(8*(c:ℝ)^8)^η) := by
      gcongr
      · dsimp only [D,R]; exact_mod_cast hrad
      · dsimp only [h]; exact_mod_cast hup
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp [M]; ring
  have hred : (c:ℝ) ≤ M*R*((c:ℝ)^8)^η := by
    apply (mul_le_mul_iff_left₀ (pow_pos hc 7)).mp
    linarith only [hmain]
  have hlog := Real.log_le_log hc hred
  rw [Real.log_mul (mul_pos hM hR).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity), Real.log_pow, Real.log_mul hM.ne' hR.ne'] at hlog
  have hcoeff : (1+ε)*(8*η) = ε := by dsimp [η]; field_simp
  have ht := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1+ε)
  have hl : Real.log c ≤ (1+ε)*Real.log M+(1+ε)*Real.log R := by
    norm_num1 at ht
    have heq : (1+ε)*(8*η)*Real.log c = ε*Real.log c := by rw [hcoeff]
    linarith only [ht, heq]
  change (c:ℝ) ≤ M^(1+ε)*R^(1+ε)
  rw [← Real.log_le_log_iff hc (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hR _)),
    Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hR _).ne',
    Real.log_rpow hM, Real.log_rpow hR]
  exact hl

end PullbackRadical
#print axioms PullbackRadical.estimates
#print axioms PullbackRadical.squarePart_pos
#print axioms PullbackRadical.classicalABC_of_firstStep
