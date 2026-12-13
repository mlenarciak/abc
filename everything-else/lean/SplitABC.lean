import SplitSextic
import Iut.Abc.Classical

namespace ABCFanout.SplitSextic
open UniqueFactorizationMonoid
noncomputable section

def LogABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ L : ℝ, ∀ a b c : ℕ, 0<a → 0<b → a.Coprime b → a+b=c →
    Real.log c ≤ Real.log (radical (a*b*c):ℕ) + ε*Real.log c + L

theorem classicalABC_iff_log : Iut.ClassicalABC ↔ LogABC := by
  constructor
  · intro H ε he
    obtain ⟨K,hK⟩ := H (ε/3) (by linarith)
    refine ⟨Real.log (max 1 K), fun a b c ha hb cp hs => ?_⟩
    have hc : 0<c := by omega
    let r := radical (a*b*c)
    have rp : 0<(r:ℝ) := by exact_mod_cast Nat.radical_pos _
    have kp : 0 < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have z := (hK a b c ha hb cp hs).trans (mul_le_mul_of_nonneg_right
      (le_max_right 1 K) (Real.rpow_nonneg rp.le _))
    have L := Real.log_le_log (show 0<(c:ℝ) by exact_mod_cast hc) z
    change Real.log c ≤ Real.log (max 1 K*(r:ℝ)^(1+ε/3)) at L
    rw [Real.log_mul kp.ne' (Real.rpow_pos_of_pos rp _).ne',Real.log_rpow rp] at L
    have rn : r ≤ c^3 := calc
      _ ≤ a*b*c := Nat.radical_le_self_iff.mpr (by positivity)
      _ ≤ c*c*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
    have cap := Real.log_le_log rp (show (r:ℝ) ≤ (c:ℝ)^3 by exact_mod_cast rn)
    rw [Real.log_pow] at cap
    change Real.log c ≤ Real.log r + _ + _
    norm_num only [Nat.cast_ofNat] at cap
    nlinarith only [L,mul_nonneg he.le (sub_nonneg.mpr cap)]
  · intro H ε he
    let d := ε/(1+ε)
    have hp : 0<1+ε := by linarith
    have ed : (1+ε)*d=ε := by dsimp [d]; field_simp
    obtain ⟨L,hL⟩ := H d (div_pos he hp)
    refine ⟨Real.exp ((1+ε)*L),fun a b c ha hb cp hs => ?_⟩
    let r := radical (a*b*c)
    have rp : 0<(r:ℝ) := by exact_mod_cast Nat.radical_pos _
    have hc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
    have z := mul_le_mul_of_nonneg_left (hL a b c ha hb cp hs) hp.le
    change _ ≤ (1+ε)*(Real.log r+d*Real.log c+L) at z
    rw [mul_add,mul_add,←mul_assoc,ed] at z
    apply (Real.log_le_log_iff hc (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos rp _))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos rp _).ne',Real.log_exp,Real.log_rpow rp]
    linarith

def LogSextic : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ L : ℝ, ∀ v t : ℕ, 0<v → 0<t → v.Coprime t →
    4*Real.log (2*v+t:ℕ) ≤ Real.log (radical (form v t):ℕ) + ε*Real.log (2*v+t:ℕ) + L

private theorem three_source {v t : ℕ} (ht : ¬3 ∣ t) : 3 ∣ source v t := by
  by_cases a : 3∣v
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a _) _
  by_cases b : 3∣v+t
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right b _) _
  apply dvd_mul_of_dvd_right
  have v0 := Nat.mod_lt v (by decide : 0<3)
  have t0 := Nat.mod_lt t (by decide : 0<3)
  rw [Nat.dvd_iff_mod_eq_zero] at a b ht ⊢
  rw [Nat.add_mod] at b ⊢
  rw [Nat.mul_mod]
  interval_cases hv : v%3 <;> interval_cases h : t%3 <;> simp_all

open FreyTransfer

private theorem frey_log {ε L : ℝ} (he : 0<ε)
    (H : ∀ a b c : ℕ, 0<a → 0<b → a.Coprime b → a+b=c →
      Real.log c ≤ Real.log (radical (a*b*c):ℕ) + (ε/6)*Real.log c + L)
    {v t : ℕ} (hv : 0<v) (ht : 0<t) (cp : v.Coprime t) (h3 : ¬3∣t) :
    4*Real.log (2*v+t:ℕ) ≤ Real.log (radical (form v t):ℕ) + ε*Real.log (2*v+t:ℕ) +
      (L+2*Real.log 2) := by
  let c := 2*v+t
  let k := K v (v+t)
  let e := E v (v+t)
  let d := D v (v+t)
  let S := radical (k^3*d^2*(27*e^2))
  let R := radical (form v t)
  have kp : 0<k := by dsimp [k,K]; positivity
  have ep : 0<e := by
    have := (coordinates v t).1
    have : 0<source v t := by unfold source; positivity
    dsimp [e]; omega
  have dp : 0<d := by
    have := (coordinates v t).2
    have : 0<partner v t := by unfold partner; positivity
    dsimp [d]; omega
  have kc : k ≤ c^2 := by dsimp [k,c,K]; ring_nf; omega
  have ck : c^2 ≤ 2*k := by dsimp [k,c,K]; ring_nf; omega
  have hN : 3 ∣ N v (v+t) := by
    rw [←(doubled (Nat.le_add_right v t)).1,(coordinates v t).1]
    exact three_source h3
  have cc : v.Coprime (v+t) := by simpa using cp
  have raw := H (d^2) (27*e^2) (k^3) (by positivity) (by positivity)
    (primitive (Nat.le_add_right v t) cc hN) (identity (Nat.le_add_right v t))
  rw [show d^2*(27*e^2)*k^3=k^3*d^2*(27*e^2) by ring] at raw
  change Real.log ((k^3:ℕ):ℝ) ≤ Real.log S + _ + _ at raw
  push_cast at raw
  rw [Real.log_pow] at raw
  have rp : 0<(R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have kp' : 0<(k:ℝ) := by exact_mod_cast kp
  have rc : (S:ℝ) ≤ (k:ℝ)*R := by exact_mod_cast frey_support hv ht (three_source h3)
  have rs := Real.log_le_log (show 0<(S:ℝ) by exact_mod_cast Nat.radical_pos _) rc
  rw [Real.log_mul kp'.ne' rp.ne'] at rs
  have a := Real.log_le_log kp' (show (k:ℝ)≤(c:ℝ)^2 by exact_mod_cast kc)
  rw [Real.log_pow] at a
  have cn : 0<(c:ℝ) := by dsimp [c]; positivity
  have b := Real.log_le_log (pow_pos cn 2) (show (c:ℝ)^2≤2*(k:ℝ) by exact_mod_cast ck)
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0) kp'.ne'] at b
  change 4*Real.log c ≤ Real.log R+ε*Real.log c+_
  norm_num only [Nat.cast_ofNat] at a b raw
  nlinarith only [raw,rs,b,mul_nonneg he.le (sub_nonneg.mpr a)]

theorem logABC_iff_sextic : LogABC ↔ LogSextic := by
  constructor
  · intro H ε he
    obtain ⟨L,hL⟩ := H (ε/6) (by linarith)
    refine ⟨L+2*Real.log 2+4*Real.log 3, fun v t hv ht cp => ?_⟩
    by_cases h : 3∣t
    · obtain ⟨k,rfl⟩ := h
      have hk : 0<k := by omega
      have cpk : k.Coprime v := cp.symm.coprime_dvd_left (dvd_mul_left _ _)
      have nv : ¬3∣v := by
        intro bad
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,bad,dvd_mul_right _ _⟩) cp
      have key := frey_log he hL hk hv cpk nv
      have dp : 0<form v (3*k) := by unfold form; positivity
      have dv : form k v ∣ form v (3*k) := by rw [normalize]; exact dvd_mul_left _ _
      have rad := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical dv dp.ne')
      have rr := Real.log_le_log (show 0<((radical (form k v):ℕ):ℝ) by exact_mod_cast Nat.radical_pos _)
        (show ((radical (form k v):ℕ):ℝ)≤(radical (form v (3*k)):ℕ) by exact_mod_cast rad)
      let c := 2*v+3*k
      let c' := 2*k+v
      have hp : 0<(c:ℝ) := by dsimp [c]; positivity
      have hp' : 0<(c':ℝ) := by dsimp [c']; positivity
      have a := Real.log_le_log hp (show (c:ℝ)≤3*(c':ℝ) by exact_mod_cast (show c≤3*c' by dsimp [c,c']; omega))
      have b := Real.log_le_log hp' (show (c':ℝ)≤(c:ℝ) by exact_mod_cast (show c'≤c by dsimp [c,c']; omega))
      rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hp'.ne'] at a
      change 4*Real.log c' ≤ _ + ε*Real.log c' + _ at key
      change 4*Real.log c ≤ _ + ε*Real.log c + _
      linarith [mul_le_mul_of_nonneg_left b he.le]
    · have key := frey_log he hL hv ht cp h
      linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤3)]
  · intro H ε he
    obtain ⟨L,hL⟩ := H ε he
    refine ⟨max (L+Real.log 2) (Real.log 2),fun a b c ha hb cp hs => ?_⟩
    suffices ordered : ∀ x y : ℕ, 0<x → x≤y → x.Coprime y → x+y=c →
        Real.log c ≤ Real.log (radical (x*y*c):ℕ) + ε*Real.log c + max (L+Real.log 2) (Real.log 2) by
      rcases le_total a b with h|h
      · exact ordered _ _ ha h cp hs
      · simpa only [Nat.mul_comm b a] using ordered b a hb h cp.symm (by omega)
    intro x y hx le cp eqc
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    by_cases ht : t=0
    · subst t
      simp only [Nat.add_zero] at cp eqc ⊢
      have h1 : x=1 := by simpa using cp
      subst x
      norm_num at eqc
      rw [←eqc]
      have hn := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
      have hr := Real.log_nonneg (show (1:ℝ)≤((radical (1*1*2):ℕ):ℝ) by exact_mod_cast Nat.radical_pos _)
      norm_num only [Nat.cast_ofNat]
      linarith only [hr,mul_nonneg he.le hn,le_max_right (L+Real.log 2) (Real.log 2)]
    have pt : 0<t := Nat.pos_of_ne_zero ht
    have key := hL x t hx pt (by simpa using cp)
    have cc : 2*x+t=c := by omega
    rw [cc] at key
    let r := radical (x*(x+t)*c)
    have rp : 0<(r:ℝ) := by exact_mod_cast Nat.radical_pos _
    have cap := direct (v:=x) pt
    unfold source at cap
    rw [cc] at cap
    have cr : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
    have q := Real.log_le_log (show 0<((radical (form x t):ℕ):ℝ) by exact_mod_cast Nat.radical_pos _)
      (show ((radical (form x t):ℕ):ℝ) ≤ 2*(c:ℝ)^3*r by exact_mod_cast cap)
    rw [Real.log_mul (by positivity) rp.ne',Real.log_mul (by norm_num : (2:ℝ)≠0)
      (pow_ne_zero _ cr.ne'),Real.log_pow] at q
    change Real.log c ≤ Real.log r+_+_
    norm_num only [Nat.cast_ofNat] at q
    linarith only [key,q,le_max_left (L+Real.log 2) (Real.log 2)]

theorem integerABC_iff_logSextic : Iut.ClassicalABCInt ↔ LogSextic :=
  Iut.classicalABC_iff_int.symm.trans (classicalABC_iff_log.trans logABC_iff_sextic)
/-- The uniform fourth-power radical benchmark with the constant on the right. -/
def SexticABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ v t : ℕ, 0<v → 0<t → v.Coprime t →
    ((2*v+t:ℕ):ℝ)^(4-ε) ≤ B*(radical (form v t):ℕ)

theorem integerABC_iff_sextic : Iut.ClassicalABCInt ↔ SexticABC := by
  rw [integerABC_iff_logSextic]
  constructor
  · intro H ε he
    obtain ⟨L,hL⟩ := H ε he
    refine ⟨Real.exp L,Real.exp_pos _,fun v t hv ht cp => ?_⟩
    have hc : 0<((2*v+t:ℕ):ℝ) := by positivity
    have hr : 0<((radical (form v t):ℕ):ℝ) := by exact_mod_cast Nat.radical_pos _
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hc _) (mul_pos (Real.exp_pos _) hr)).mp
    rw [Real.log_rpow hc,Real.log_mul (Real.exp_pos _).ne' hr.ne',Real.log_exp]
    linarith only [hL v t hv ht cp]
  · intro H ε he
    obtain ⟨B,hB,K⟩ := H ε he
    refine ⟨Real.log B,fun v t hv ht cp => ?_⟩
    have hc : 0<((2*v+t:ℕ):ℝ) := by positivity
    have hr : 0<((radical (form v t):ℕ):ℝ) := by exact_mod_cast Nat.radical_pos _
    have L := Real.log_le_log (Real.rpow_pos_of_pos hc _) (K v t hv ht cp)
    rw [Real.log_rpow hc,Real.log_mul hB.ne' hr.ne'] at L
    linarith only [L]

#print axioms integerABC_iff_sextic
#print axioms integerABC_iff_logSextic
end
end ABCFanout.SplitSextic
