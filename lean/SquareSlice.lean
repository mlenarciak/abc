import Cubic

namespace SquareSlice
open UniqueFactorizationMonoid Iut

def x (s t : ℕ) := t*(2*s^3+t^3)
def y (s t : ℕ) := s*(4*t^3-s^3)
def z (s t : ℕ) := 2*t^6-(10*s^3*t^3+s^6)
noncomputable def rad (s t : ℕ) := radical (s*t*(t-s))

private theorem radmul (m n : ℕ) : radical (m*n) ≤ radical m*radical n :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

theorem second {s t : ℕ} (hs : 0<s) (hq : 4*s≤t) (hp : s.Coprime t) (h3 : 3 ∣ s*t) :
    0 < y s t ∧ y s t < x s t ∧ (x s t).Coprime (y s t) ∧
    Cubic.D (x s t) (y s t) = (z s t)^2 ∧ t^6 ≤ z s t ∧
    t^4 ≤ x s t ∧ x s t ≤ 3*t^4 ∧
    rad (y s t) (x s t) ≤ 24*t^9*rad s t := by
  have ht : 0<t := by omega
  have hst : s<t := by omega
  have hp3 := Nat.pow_le_pow_left hq 3
  rw [mul_pow] at hp3
  norm_num1 at hp3
  have h1 : s^3 ≤ 4*t^3 := by omega
  have h2 : 10*s^3*t^3+s^6 ≤ t^6 := by
    have H := Nat.mul_le_mul_right (t^3) hp3
    have H' := Nat.mul_le_mul_left (s^3) hp3
    nlinarith only [H,H']
  have hZ : t^6 ≤ z s t := by dsimp [z]; omega
  have hsum : (t+s)^3 < 2*t^3 := by
    have H := Nat.pow_le_pow_left (show 4*(t+s) ≤ 5*t by omega) 3
    rw [mul_pow,mul_pow] at H
    have ht3 := pow_pos ht 3
    norm_num1 at H
    omega
  have diff : x s t-y s t = (t-s)*(2*t^3-(t+s)^3) ∧ y s t < x s t := by
    have h : x s t = y s t + (t-s)*(2*t^3-(t+s)^3) := by
      dsimp [x,y]; zify [hst.le,h1,hsum.le]; ring
    have H := Nat.mul_pos (Nat.sub_pos_of_lt hst) (Nat.sub_pos_of_lt hsum)
    omega
  have posY : 0 < y s t := by apply Nat.mul_pos hs; apply Nat.sub_pos_of_lt; have := pow_pos ht 3; omega
  have posX := lt_trans posY diff.2
  have htx : t^4 ≤ x s t := by dsimp [x]; nlinarith only [Nat.zero_le (t*s^3)]
  have hxt : x s t ≤ 3*t^4 := by
    exact (Nat.mul_le_mul_left t (by omega : 2*s^3+t^3 ≤ 3*t^3)).trans_eq (by ring)
  refine ⟨posY,diff.2,?_,?_,hZ,htx,hxt,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hpr hpx hpy
    haveI : Fact p.Prime := ⟨hpr⟩
    have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
    have hy := (ZMod.natCast_eq_zero_iff _ _).mpr hpy
    dsimp [x] at hx
    dsimp [y] at hy
    push_cast [Nat.cast_sub h1] at hx hy
    have hcop : ¬((s:ZMod p)=0 ∧ (t:ZMod p)=0) := by
      rintro ⟨a,b⟩
      exact (Nat.not_coprime_of_dvd_of_dvd hpr.one_lt ((ZMod.natCast_eq_zero_iff ..).mp a)
        ((ZMod.natCast_eq_zero_iff ..).mp b)) hp
    have hnS : (s:ZMod p)≠0 := by intro hh; simp [hh] at hx; exact hcop ⟨hh,hx⟩
    have hnT : (t:ZMod p)≠0 := by intro hh; simp [hh] at hy; exact hcop ⟨hy,hh⟩
    have hA := (mul_eq_zero.mp hx).resolve_left hnT
    have hB := (mul_eq_zero.mp hy).resolve_left hnS
    have H : (3:ZMod p)^2*(s:ZMod p)^3 = 0 := by linear_combination 4*hA-hB
    have Hz := (mul_eq_zero.mp H).resolve_right (pow_ne_zero _ hnS)
    have H3 : (3:ZMod p)=0 := by simpa using Hz
    have heq : p=3 := (Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 3)).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp H3)
    have HH := (ZMod.natCast_eq_zero_iff (s*t) p).mpr (heq ▸ h3)
    push_cast at HH
    exact (mul_ne_zero hnS hnT) HH
  · dsimp [Cubic.D,x,y,z]
    have hZ' : 10*s^3*t^3+s^6≤2*t^6 := by omega
    have H : (y s t)^3 ≤ 4*(x s t)^3 := by
      have := Nat.pow_le_pow_left diff.2.le 3
      omega
    dsimp [x,y] at H
    zify [H,h1,hZ']; ring
  · let A := 2*s^3+t^3
    let B := 4*t^3-s^3
    let E := 2*t^3-(t+s)^3
    have H : y s t*x s t*(x s t-y s t) = (s*t*(t-s))*(A*B*E) := by rw [diff.1]; dsimp [x,y,A,B,E];ring
    have Hpos : 0 < A*B*E := by
      have HA : 0<A := by dsimp [A];positivity
      have HB : 0<B := by dsimp [B]; have := pow_pos ht 3;omega
      have HE : 0<E := Nat.sub_pos_of_lt hsum
      positivity
    have hcost : A*B*E≤24*t^9 := by
      have hA : A ≤ 3*t^3 := by dsimp [A]; omega
      have hB : B ≤ 4*t^3 := Nat.sub_le ..
      have hE : E ≤ 2*t^3 := Nat.sub_le ..
      calc
        _ ≤ (3*t^3)*(4*t^3)*(2*t^3) := by gcongr
        _ = _ := by ring
    change radical (y s t*x s t*(x s t-y s t)) ≤ _
    rw [H]
    exact (radmul ..).trans ((Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff.mpr Hpos.ne').trans hcost)).trans_eq (Nat.mul_comm ..))

theorem first {a b c : ℕ} (ha : 0<a) (hab : a≤b) (hadd : a+b=c) (hc : a.Coprime b) :
    ∃ s t : ℕ, 0<s ∧ 4*s≤t ∧ s.Coprime t ∧ 3 ∣ s*t ∧ c^8≤4*t ∧ t≤c^8 ∧
      rad s t ≤ 8*radical (a*b*c)*c^7 := by
  let p := a^4
  let q := c^4
  let m := 4*p*(q-p)
  let n := q^2
  let g := m.gcd n
  let s := m/g
  let t := n/g
  have hh : 2*a≤c := by omega
  have hcp : a.Coprime c := by simpa [← hadd] using hc
  have hac : a<c := by omega
  have hC : 0<c := by omega
  have hq : 0<q := by dsimp [q]; positivity
  have hq16 : 16*p≤q := by
    have H := Nat.pow_le_pow_left hh 4
    simpa [mul_pow,p,q] using H
  have hpp : 0<p := by dsimp [p]; positivity
  have hpq : p<q := by omega
  have hhpos : 0<q-p := Nat.sub_pos_of_lt hpq
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hs : g*s=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ht : g*t=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hst : s.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  have hcop : (p*(q-p)).Coprime n := ((hcp.pow_left 4 |>.pow_right 4).mul_left
    ((Nat.coprime_self_sub_left hpq.le).mpr (hcp.pow_left 4 |>.pow_right 4))).pow_right 2
  have hg4 : g ∣ 4 := by
    have hd := Nat.gcd_mul_left_dvd_mul_gcd n 4 (p*(q-p))
    rw [hcop.gcd_eq_one,mul_one] at hd
    exact (by simpa only [g,m,mul_assoc] using hd.trans (Nat.gcd_dvd_left ..))
  have hg' := Nat.le_of_dvd (by decide : 0<4) hg4
  have hs4 : 4*s≤t := by
    apply Nat.le_of_mul_le_mul_left (c:=g) _ hg
    rw [show g*(4*s)=4*(g*s) by ring,hs,ht]
    change 4*(4*p*(q-p)) ≤ q^2
    calc
      _ = (16*p)*(q-p) := by ring
      _ ≤ q*q := Nat.mul_le_mul hq16 (Nat.sub_le ..)
      _ = _ := by ring
  have h3 : 3 ∣ m*n := by
    have H : ∀ a c : ZMod 3, 4*a^4*(c^4-a^4)*(c^4)^2=0 := by decide
    apply (ZMod.natCast_eq_zero_iff ..).mp
    dsimp [m,n,p,q]
    push_cast [Nat.cast_sub (show a^4≤c^4 from hpq.le)]
    exact H _ _
  have hn3 : ¬3 ∣ g := fun h => (by decide : ¬3 ∣ 4) (h.trans hg4)
  have h3st : 3 ∣ s*t := by
    rw [← hs,← ht,show g*s*(g*t)=g^2*(s*t) by ring] at h3
    exact ((show Nat.Prime 3 by decide).dvd_mul.mp h3).resolve_left
      (fun h => hn3 ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hnC : n=c^8 := by dsimp [n,q];ring
  refine ⟨s,t,Nat.div_pos (Nat.gcd_le_left n hm) hg,hs4,hst,h3st,?_,?_,?_⟩
  · rw [← hnC, ← ht]; exact Nat.mul_le_mul_right _ hg'
  · change n/g ≤ c^8; rw [← hnC]; exact Nat.div_le_self ..
  · let k := (c+a)*(c^2+a^2)
    let L := q-2*p
    have hL : 0<L := by dsimp [L]; omega
    have hk : 0<k := by dsimp [k];positivity
    have hqp : q-p=b*k := by
      dsimp [p,q,k]; zify [Nat.pow_le_pow_left hac.le 4]; rw [← hadd]; push_cast; ring
    have hle : 4*p*(q-p) ≤ q^2 := by
      calc
        _ ≤ (16*p)*(q-p) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ q*q := Nat.mul_le_mul hq16 (Nat.sub_le ..)
        _ = _ := by ring
    have hL2 : n-m=L^2 := by
      dsimp [n,m,L]
      zify [hpq.le, show 2*p≤q by omega, hle]; ring
    have hd : s*t*(t-s) ∣ m*n*(n-m) := ⟨g^3,by rw [← hs,← ht,← Nat.mul_sub];ring⟩
    let E := 2*(a*b*c)*k*L
    have hb : 0 < b := by omega
    have he : 0 < E := by dsimp [E]; positivity
    have hd2 : m*n*(n-m) ∣ E^8 := by
      rw [hL2]
      change 4*p*(q-p)*n*L^2 ∣ E^8
      rw [hqp,hnC]
      exact ⟨64*a^4*b^7*k^7*L^6,by dsimp [E,p];ring⟩
    have hr := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical (hd.trans hd2) (pow_ne_zero 8 he.ne'))
    rw [radical_pow _ (by decide : 8 ≠ 0)] at hr
    have hkc : k ≤ 4*c^3 := by
      have hh2 := Nat.pow_le_pow_left hac.le 2
      calc
        k ≤ (2*c)*(2*c^2) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    calc
      rad s t ≤ radical E := hr
      _ ≤ ((radical 2*radical (a*b*c))*radical k)*radical L :=
        (radmul ..).trans (Nat.mul_le_mul_right _ ((radmul ..).trans (Nat.mul_le_mul_right _ (radmul ..))))
      _ ≤ ((2*radical (a*b*c))*(4*c^3))*c^4 := by
        gcongr
        · exact Nat.radical_le_self_iff.mpr (by decide)
        · exact (Nat.radical_le_self_iff.mpr hk.ne').trans hkc
        · exact (Nat.radical_le_self_iff.mpr hL.ne').trans (Nat.sub_le ..)
      _ = _ := by ring

/-- The witness is quantified as an integer square root of the actual cubic. -/
def Criterion : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ X Y Z : ℕ, 0<Y → Y<X →
    X.Coprime Y → Cubic.D X Y = Z^2 → (X:ℝ)*(Z:ℝ) ≤ K*(rad Y X:ℝ)*(X:ℝ)^ε

theorem of_abc (abc : Iut.ClassicalABC) : Criterion := by
  intro ε hε
  obtain ⟨K,h⟩ := Cubic.criterion_of_abc abc ε hε
  refine ⟨K,fun X Y Z hY hYX hcp hZ => ?_⟩
  have hh := h X Y hY hYX hcp
  have he : 0<Cubic.excess X Y := Nat.div_pos (Nat.radical_le_self_iff.mpr (by dsimp [Cubic.C];positivity)) (Nat.radical_pos _)
  have hz : Cubic.Z X Y=Z := by simp [Cubic.Z,hZ,Nat.floorRoot_pow_self]
  have hr : Cubic.R X Y=rad Y X := by dsimp [Cubic.R,rad];rw [Nat.mul_comm X Y]
  rw [hr,hz] at hh
  refine le_trans ?_ hh
  exact_mod_cast Nat.mul_le_mul_right Z (Nat.le_mul_of_pos_right X he)

private theorem ordered (test : Criterion) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0<a → a≤b → a+b=c → a.Coprime b →
      (c:ℝ) ≤ K*((radical (a*b*c):ℕ):ℝ)^(1+ε) := by
  let δ := ε/(32*(1+ε))
  have hd : 0<δ := by dsimp [δ];positivity
  obtain ⟨K0,h⟩ := test δ hd
  let K := max 1 K0
  have hK : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let M := 768*K*(3:ℝ)^δ
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨M^(1+ε),fun a b c ha hab hs hcp => ?_⟩
  obtain ⟨s,t,hs0,hst,hcp',h3,hc8,ht8,hr⟩ := first ha hab hs hcp
  obtain ⟨hy,hxy,hprim,hD,hz,hx,hx',hr'⟩ := second hs0 hst hcp' h3
  have htest := h (x s t) (y s t) (z s t) hy hxy hprim hD
  let R := radical (a*b*c)
  have hc : 0 < (c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hR : 0 < (R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have x32 : x s t ≤ 3*c^32 := calc
    _ ≤ 3*t^4 := hx'
    _ ≤ 3*(c^8)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht8 _)
    _ = _ := by ring
  have hrad : rad (y s t) (x s t) ≤ 192*t^9*R*c^7 := calc
    _ ≤ 24*t^9*rad s t := hr'
    _ ≤ 24*t^9*(8*R*c^7) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring
  have hlow : t^10 ≤ x s t*z s t := (show t^10=t^4*t^6 by ring).le.trans (Nat.mul_le_mul hx hz)
  have he : (t:ℝ) ≤ 192*K*(R:ℝ)*(c:ℝ)^7*(3*(c:ℝ)^32)^δ := by
    apply (mul_le_mul_iff_left₀ (pow_pos ht 9)).mp
    calc
      _ = (t:ℝ)^10 := by ring
      _ ≤ (x s t:ℝ)*(z s t:ℝ) := by exact_mod_cast hlow
      _ ≤ _ := htest
      _ ≤ K*(192*(t:ℝ)^9*(R:ℝ)*(c:ℝ)^7)*(3*(c:ℝ)^32)^δ := by
        apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right 1 K0) (by positivity)) (by positivity))
        gcongr
        · exact_mod_cast hrad
        · exact_mod_cast x32
      _ = _ := by ring
  have hc1 : (c:ℝ) ≤ M*(R:ℝ)*((c:ℝ)^32)^δ := by
    apply (mul_le_mul_iff_left₀ (pow_pos hc 7)).mp
    calc
      _ = (c:ℝ)^8 := by ring
      _ ≤ 4*(t:ℝ) := by exact_mod_cast hc8
      _ ≤ 4*(192*K*(R:ℝ)*(c:ℝ)^7*(3*(c:ℝ)^32)^δ) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp [M]; ring
  have hl := Real.log_le_log hc hc1
  rw [Real.log_mul (mul_pos hM hR).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity),Real.log_pow,Real.log_mul hM.ne' hR.ne'] at hl
  have heq : (1+ε)*(32*δ)=ε := by dsimp [δ];field_simp
  have h2 := mul_le_mul_of_nonneg_left hl (by linarith : 0≤1+ε)
  norm_num1 at h2
  have hh : (1+ε)*(32*δ)*Real.log c=ε*Real.log c := by rw [heq]
  change (c:ℝ) ≤ M^(1+ε)*(R:ℝ)^(1+ε)
  rw [← Real.log_le_log_iff hc (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hR _)),
    Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hR _).ne',
    Real.log_rpow hM, Real.log_rpow hR]
  linarith only [h2,hh]

theorem classicalABC_iff : Iut.ClassicalABC ↔ Criterion := by
  refine ⟨of_abc,?_⟩
  intro h ε hε
  obtain ⟨K,hK⟩ := ordered h hε
  refine ⟨K,fun a b c ha hb hab hc => ?_⟩
  rcases le_total a b with h | h
  · exact hK a b c ha h hc hab
  · simpa only [Nat.mul_comm b a] using hK b a c hb h ((Nat.add_comm ..).trans hc) hab.symm

end SquareSlice
#print axioms SquareSlice.second
#print axioms SquareSlice.classicalABC_iff
