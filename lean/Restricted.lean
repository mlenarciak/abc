import Mathlib
import CyclotomicAddition
import Iut.Abc.Classical

namespace Restricted
open UniqueFactorizationMonoid

def D (a c : ℕ) := c^6-a^6
def F (a c : ℕ) := a^12+(D a c)*c^6
def H (a c : ℕ) := c^6-2*a^6
def U (a c : ℕ) := a^12*(D a c)^2*((D a c)^2+2*c^12)*(a^12+2*c^12)
def V (a c : ℕ) := (c^18*H a c)^2

theorem support {a c p : ℕ} [Fact p.Prime] (h : a≤c) (hc : a.Coprime c)
    (hp : p.Prime) (hd : p ∣ F a c) :
    orderOf ((a:ZMod p)/c)=36 ∧ p%36=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [F,D,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.pow_le_pow_left h 6)] at he
  have hdis : ¬((a:ZMod p)=0 ∧ (c:ZMod p)=0) := by
    rintro ⟨ha,hc'⟩
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff ..).mp ha)
      ((ZMod.natCast_eq_zero_iff ..).mp hc') hc
  have hc' : (c:ZMod p)≠0 := by
    intro e
    simp [e] at he
    exact hdis ⟨he,e⟩
  have f : ((a:ZMod p)/c)^12-((a:ZMod p)/c)^6+1=0 := by
    field_simp
    linear_combination he
  let t := (a:ZMod p)/c
  have ht : t ≠ 0 := by intro e; change t^12-t^6+1=0 at f; simp [e] at f
  have hne (l : ℕ) (hl : l.Prime) (hloc : ∀ t : ZMod l, t^12-t^6+1 ≠ 0) : (l:ZMod p) ≠ 0 := by
    intro e
    obtain rfl : p=l := (Nat.prime_dvd_prime_iff_eq hp hl).mp ((ZMod.natCast_eq_zero_iff ..).mp e)
    exact hloc _ f
  have ho := CyclotomicAddition.exact_order _ (hne 2 Nat.prime_two (by decide)) (hne 3 Nat.prime_three (by decide)) f
  have hf := ZMod.orderOf_dvd_card_sub_one ht
  change orderOf ((a:ZMod p)/c) ∣ p-1 at hf
  rw [ho] at hf
  obtain ⟨k,hk⟩ := hf
  have := hp.one_lt
  exact ⟨ho,by omega⟩

theorem actual {a c : ℕ} (ha : 0<a) (hh : 2*a≤c) (hc : a.Coprime c) :
    0<U a c ∧ 0<V a c ∧ U a c+V a c=(F a c)^4 ∧
    (U a c).Coprime (V a c) ∧ (∀ p : ℕ, p.Prime → p∣(F a c)^4 → p%36=1) := by
  have hac : a<c := by omega
  have hpow := Nat.pow_le_pow_left hh 6
  rw [mul_pow] at hpow
  norm_num1 at hpow
  have hD : 0<D a c := by unfold D;exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hac (by decide))
  have hH : 0<H a c := by unfold H; have := Nat.pow_pos ha (n:=6); omega
  have hF : 0<F a c := by unfold F; positivity
  have hcast : 2*a^6≤c^6 := by omega
  have hcpos : 0<c := by omega
  have hsum : U a c+V a c=(F a c)^4 := by
    zify [U,V,F,H,D,hcast,Nat.pow_le_pow_left hac.le 6]
    ring
  refine ⟨by unfold U; positivity,by unfold V; positivity,hsum,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    letI : Fact p.Prime := ⟨hp⟩
    have hpf := hp.dvd_of_dvd_pow (hsum ▸ dvd_add hpu hpv)
    have h36 := (support hac.le hc hp hpf).2
    have hn3 : (3:ZMod p) ≠ 0 := by
      intro e
      have hh' := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff ..).mp e)
      omega
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hpv
    have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hpf
    simp only [F,D,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.pow_le_pow_left hac.le 6)] at hf
    have hcu : (c:ZMod p) ≠ 0 := by
      intro e
      simp [e] at hf
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff ..).mp hf)
        ((ZMod.natCast_eq_zero_iff ..).mp e) hc
    simp [V,H,Nat.cast_sub hcast,hcu] at hv
    exact (mul_ne_zero hn3 (pow_ne_zero 12 hcu)) (by linear_combination 4*hf - ((c:ZMod p)^6-2*(a:ZMod p)^6)*hv)
  · intro p hp hpf
    letI : Fact p.Prime := ⟨hp⟩
    exact (support hac.le hc hp (hp.dvd_of_dvd_pow hpf)).2

private theorem powers_divide (a b c d j l m h f : ℕ) :
    a^12*(b*d*j)^2*l*m*(c^18*h)^2*f^4 ∣ (a*b*c*d*j*l*m*h*f)^36 := by
  refine ⟨a^24*b^34*d^34*j^34*l^35*m^35*h^34*f^32,?_⟩
  ring

set_option maxHeartbeats 500000 in
theorem transfer {a b c : ℕ} (ha : 0<a) (hh : a≤b) (hab : a+b=c) :
    c^48 ≤ 16*(F a c)^4 ∧ (F a c)^4 ≤ c^48 ∧
    radical (U a c*V a c*(F a c)^4) ≤ 54*c^47*radical (a*b*c) := by
  have hc : 0<c := by omega
  have hac : a<c := by omega
  have h6 := Nat.pow_le_pow_left (show 2*a≤c by omega) 6
  rw [mul_pow] at h6
  norm_num1 at h6
  have hac6 := Nat.pow_le_pow_left hac.le 6
  have hD : 0<D a c := by unfold D;exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hac (by decide))
  have hDc : D a c≤c^6 := Nat.sub_le ..
  have hH : 0<H a c := by unfold H; have := Nat.pow_pos ha (n:=6); omega
  have hF : 0<F a c := by unfold F; positivity
  have hFup : F a c≤c^12 := by
    have hh := Nat.mul_le_mul_right (a^6) hac6
    dsimp [F,D]; nlinarith only [hh,congrArg (fun n : ℕ => n*c^6) (Nat.sub_add_cancel hac6)]
  have hFlo : c^12≤2*F a c := by
    have h1 := Nat.mul_le_mul_right (c^6) h6
    dsimp [F,D]; nlinarith only [h1,congrArg (fun n : ℕ => n*c^6) (Nat.sub_add_cancel hac6),Nat.zero_le (a^12)]
  refine ⟨?_,?_,?_⟩
  · calc
      c^48=(c^12)^4 := by ring
      _ ≤ (2*F a c)^4 := Nat.pow_le_pow_left hFlo _
      _ = _ := by ring
  · exact (Nat.pow_le_pow_left hFup 4).trans_eq (by ring)
  · let j := c^4+c^2*a^2+a^4
    let l := (D a c)^2+2*c^12
    let m := a^12+2*c^12
    let E := a*b*c*(a+c)*j*l*m*H a c*F a c
    have hj : 0<j := by dsimp [j]; positivity
    have hl : 0 < l := by dsimp [l]; positivity
    have hm : 0 < m := by dsimp [m]; positivity
    have hb : 0<b := by omega
    have hE : 0<E := by dsimp [E];positivity
    have hd : D a c=b*(a+c)*j := by
      dsimp [D,j]; zify [hac6] at hab ⊢;rw [← hab];ring
    have div : U a c*V a c*(F a c)^4 ∣ E^36 := by
      change a^12*(D a c)^2*l*m*(c^18*H a c)^2*(F a c)^4 ∣ _
      rw [hd]; exact powers_divide .. 
    have hr := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical div (pow_ne_zero 36 hE.ne'))
    rw [radical_pow _ (by decide : 36 ≠ 0)] at hr
    let other := (a+c)*j*l*m*H a c*F a c
    have ho : 0<other := by dsimp [other];positivity
    have hj' : j≤3*c^4 := by
      have h1 := Nat.pow_le_pow_left hac.le 4
      have h2 := Nat.mul_le_mul_left (c^2) (Nat.pow_le_pow_left hac.le 2)
      dsimp [j];nlinarith only [h1,h2]
    have hl' : l≤3*c^12 := by
      have h1 := Nat.pow_le_pow_left hDc 2
      dsimp [l];nlinarith only [h1]
    have hm' : m≤3*c^12 := by dsimp [m];have := Nat.pow_le_pow_left hac.le 12;omega
    have ho' : other≤54*c^47 := calc
      _ ≤ (2*c)*(3*c^4)*(3*c^12)*(3*c^12)*c^6*c^12 := by
        dsimp only [other];gcongr
        · omega
        · exact Nat.sub_le ..
      _ = _ := by ring
    calc
      _ ≤ radical E := hr
      _ = radical ((a*b*c)*other) := by dsimp [E,other]; congr 1; ac_rfl
      _ ≤ radical (a*b*c)*radical other := Nat.le_of_dvd (by positivity) radical_mul_dvd
      _ ≤ radical (a*b*c)*(54*c^47) := Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff.mpr ho.ne').trans ho')
      _ = _ := by ring

def Criterion : Prop := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ u v w : ℕ,
  0<u → 0<v → u.Coprime v → u+v=w → IsSquare v → (∃ f : ℕ, w=f^4) →
  (∀ p : ℕ, p.Prime → p∣w → p%36=1) →
  (w:ℝ)≤K*((radical (u*v*w):ℕ):ℝ)^(1+ε)

private theorem ordered (test : Criterion) {ε : ℝ} (he : 0<ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0<a → a≤b → a+b=c → a.Coprime b →
    (c:ℝ)≤K*((radical (a*b*c):ℕ):ℝ)^(1+ε) := by
  let δ := ε/(48+47*ε)
  have hd : 0<δ := by dsimp [δ];positivity
  have heq : (1+ε)*(1-47*δ)=1+δ := by dsimp [δ];field_simp;ring
  obtain ⟨K0,hK0⟩ := test δ hd
  let K := max 1 K0
  have hK : 0<K := zero_lt_one.trans_le (le_max_left ..)
  let M := 16*K*(54:ℝ)^(1+δ)
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨M^((1+ε)/(1+δ)),fun a b c ha hab hs hcp => ?_⟩
  have hc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hac : a.Coprime c := by rw [← hs];simpa using hcp
  obtain ⟨hu,hv,hsum,hcop,hpr⟩ := actual ha (by omega : 2*a≤c) hac
  obtain ⟨hlo,_,hr⟩ := transfer ha hab hs
  have ht := hK0 _ _ _ hu hv hcop hsum
    (show IsSquare (V a c) from ⟨c^18*H a c, by simp [V,pow_two]⟩) ⟨_,rfl⟩ hpr
  let R := radical (a*b*c)
  have hR : 0<(R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have hh : (c:ℝ)^48 ≤ M*((c:ℝ)^47*(R:ℝ))^(1+δ) := calc
    _ ≤ 16*(((F a c)^4:ℕ):ℝ) := by exact_mod_cast hlo
    _ ≤ 16*(K0*((radical (U a c*V a c*(F a c)^4):ℕ):ℝ)^(1+δ)) := by gcongr
    _ ≤ 16*(K*(54*((c:ℝ)^47*(R:ℝ)))^(1+δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 K0) (by positivity))
      gcongr
      exact_mod_cast (hr.trans_eq (by ring))
    _ = _ := by dsimp [M];rw [Real.mul_rpow (by norm_num) (by positivity)];ring
  have hl := Real.log_le_log (pow_pos hc 48) hh
  rw [Real.log_pow,Real.log_mul hM.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity),Real.log_mul (pow_pos hc 47).ne' hR.ne', Real.log_pow] at hl
  change (c:ℝ) ≤ M^((1+ε)/(1+δ))*(R:ℝ)^(1+ε)
  rw [← Real.log_le_log_iff hc (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hR _)),
    Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hR _).ne',
    Real.log_rpow hM, Real.log_rpow hR]
  have hscale : 0<(1+ε)/(1+δ) := by positivity
  have hn : (1+ε)/(1+δ)*(1-47*δ)=1 := by field_simp; linarith only [heq]
  have h2 := mul_le_mul_of_nonneg_left hl hscale.le
  have h3 : (1+ε)/(1+δ)*(1+δ)=1+ε := by field_simp
  linear_combination h2 - congrArg (fun w : ℝ => w*Real.log c) hn +
    congrArg (fun w : ℝ => w*Real.log R) h3

theorem classicalABC_iff : Iut.ClassicalABC ↔ Criterion := by
  refine ⟨?_,?_⟩
  · intro abc ε he
    obtain ⟨K,h⟩ := abc ε he
    exact ⟨K,fun u v w hu hv hc hs _ _ _ => h u v w hu hv hc hs⟩
  · intro h ε he
    obtain ⟨K,hK⟩ := ordered h he
    refine ⟨K,fun a b c ha hb hab hc => ?_⟩
    rcases le_total a b with h | h
    · exact hK a b c ha h hc hab
    · simpa only [Nat.mul_comm b a] using hK b a c hb h ((Nat.add_comm ..).trans hc) hab.symm

end Restricted
#print axioms Restricted.support
#print axioms Restricted.actual

#print axioms Restricted.transfer

#print axioms Restricted.classicalABC_iff
