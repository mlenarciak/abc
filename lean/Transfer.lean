import SquareSlice
import RationalSlice

namespace RationalSlice.Transfer
set_option linter.unusedSimpArgs false
open UniqueFactorizationMonoid
open RationalSlice

def Criterion : Prop := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ x y z : ℕ, 0<y → y<x →
  x.Coprime y → Cubic.D x y=z^2 → (∃ r : ℤ, r^3-3*(x:ℤ)*r+(z:ℤ)=0) →
  (x:ℝ)*(z:ℝ) ≤ K*(SquareSlice.rad y x:ℝ)*(x:ℝ)^ε

theorem of_abc (h : Iut.ClassicalABC) : Criterion := by
  intro ε he
  obtain ⟨K,hK⟩ := SquareSlice.of_abc h ε he
  exact ⟨K,fun x y z hy hxy hp hz _ => hK x y z hy hxy hp hz⟩

private def si (q p : ℕ) := 3*p^2*q
private def ti (q p : ℕ) := q^3-p^3

theorem intermediate {p q : ℕ} (hp : 0<p) (h : 4*p≤q) (hc : p.Coprime q) (h3 : 3∣p*q) :
    0<si q p ∧ 4*si q p ≤ ti q p ∧ (si q p).Coprime (ti q p) ∧
    3∣si q p*ti q p ∧ q^3≤2*ti q p ∧ ti q p≤q^3 := by
  have hpq : p≤q := by omega
  have hq : 0<q := by omega
  have h1 := Nat.pow_le_pow_left h 2
  have h2 := Nat.mul_le_mul_right q h1
  have h3p := Nat.pow_le_pow_left h 3
  ring_nf at h2 h3p
  refine ⟨by dsimp [si];positivity,?_,?_,?_,?_,Nat.sub_le ..⟩
  · dsimp [si,ti]; nlinarith only [h2,h3p,Nat.sub_add_cancel (Nat.pow_le_pow_left hpq 3)]
  · apply Nat.coprime_of_dvd
    intro l hl hls hlt
    letI : Fact l.Prime := ⟨hl⟩
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hlt
    have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hls
    simp only [ti, Nat.cast_sub (Nat.pow_le_pow_left hpq 3), Nat.cast_pow] at hh
    simp only [si,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hs
    have hdis : (q:ZMod l)≠0 ∨ (p:ZMod l)≠0 := by
      by_contra! hbad
      exact Nat.not_coprime_of_dvd_of_dvd hl.one_lt ((ZMod.natCast_eq_zero_iff ..).mp hbad.2)
        ((ZMod.natCast_eq_zero_iff ..).mp hbad.1) hc
    have hh3 : (3:ZMod l)=0 → (q:ZMod l)^3 ≠ (p:ZMod l)^3 := by
      intro he heq
      have hl3 : l=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        ((ZMod.natCast_eq_zero_iff 3 l).mp he) |>.resolve_left hl.ne_one
      have hz := (ZMod.natCast_eq_zero_iff (p*q) l).mpr (hl3 ▸ h3)
      push_cast at hz
      rcases mul_eq_zero.mp hz with hz | hz <;> simp [hz] at heq hdis <;> first | tauto | exact pow_ne_zero 3 hdis heq.symm
    exact (intermediate_primitive _ _ hdis hh3).elim (fun hn => hn hs) (fun hn => hn hh)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _
  · dsimp [ti];omega

set_option maxHeartbeats 1200000 in
theorem output {p q : ℕ} (hp : 0<p) (h : 4*p≤q) (hc : p.Coprime q) (h3 : 3∣p*q) :
    ∃ x y z : ℕ, 0<y ∧ y<x ∧ x.Coprime y ∧ Cubic.D x y=z^2 ∧
    (∃ r : ℤ, r^3-3*(x:ℤ)*r+(z:ℤ)=0) ∧ q^30≤1024*(x*z) ∧ x≤3*q^12 ∧
    SquareSlice.rad y x ≤ 5000*q^29*SquareSlice.rad p q := by
  obtain ⟨hs,hst,hcp,hp3,hlo,hhi⟩ := intermediate hp h hc h3
  obtain ⟨hy,hyx,hxy,hD,hz,hx,hxup,_⟩ := SquareSlice.second hs hst hcp hp3
  let x := SquareSlice.x (si q p) (ti q p)
  let y := SquareSlice.y (si q p) (ti q p)
  let z := SquareSlice.z (si q p) (ti q p)
  have ht : 0<ti q p := by omega
  have hpq : p≤q := by omega
  change y<x at hyx
  have hqp := Nat.pow_le_pow_left hpq 3
  have hst' : si q p≤ti q p := by omega
  have hst3 := Nat.pow_le_pow_left hst' 3
  have hst4 := Nat.pow_le_pow_left hst 3
  have hst6 := Nat.pow_le_pow_left hst 6
  have hm := Nat.mul_le_mul_right ((ti q p)^3) hst4
  simp only [mul_pow] at hst6 hm
  have hm' : 64*((si q p)^3*(ti q p)^3)≤(ti q p)^6 := by nlinarith only [hm]
  have h6' : 4096*(si q p)^6≤(ti q p)^6 := by norm_num1 at hst6; exact hst6
  have hzsub : 10*(si q p)^3*(ti q p)^3+(si q p)^6 ≤ 2*(ti q p)^6 := by nlinarith only [hm',h6',Nat.zero_le ((si q p)^3*(ti q p)^3),Nat.zero_le ((si q p)^6)]
  have hxcast : (x:ℤ)= X (q:ℤ) p := by simp [x,SquareSlice.x,X,T,S,si,ti,Nat.cast_sub hqp]
  have hycast : (y:ℤ)= Y (q:ℤ) p := by
    dsimp only [y,SquareSlice.y]
    rw [Nat.cast_mul,Nat.cast_sub (show (si q p)^3≤4*(ti q p)^3 by omega)]
    simp [Y,T,S,si,ti,Nat.cast_sub hqp]
  have hzcast : (z:ℤ)= -Z (q:ℤ) p := by
    dsimp only [z,SquareSlice.z]
    rw [Nat.cast_sub hzsub]
    simp [Z,T,S,si,ti,Nat.cast_sub hqp]
    ring
  refine ⟨x,y,z,hy,hyx,hxy,hD,⟨-root (q:ℤ) p,?_⟩,?_,?_,?_⟩
  · rw [hxcast,hzcast]
    linear_combination -integral_root (q:ℤ) (p:ℤ)
  · calc
      q^30 = (q^3)^10 := by ring
      _ ≤ (2*ti q p)^10 := Nat.pow_le_pow_left hlo _
      _ = 1024*((ti q p)^4*(ti q p)^6) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hz)
  · calc
      x ≤ 3*(ti q p)^4 := hxup
      _ ≤ 3*(q^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi 4)
      _ = _ := by ring
  · let f := (q^2+q*p+p^2)*(2*(si q p)^3+(ti q p)^3)*(q^3-4*p^3)*(x-y)*(2*q^3+p^3)
    have hq4 := Nat.pow_le_pow_left h 3
    ring_nf at hq4
    have h4 : 4*p^3≤q^3 := by omega
    have hg : (f:ℤ)=cofactor (q:ℤ) p := by
      simp only [f,cofactor,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
        Nat.cast_sub h4,Nat.cast_sub hyx.le,hxcast,hycast]
      simp [S,T,si,ti,Nat.cast_sub hqp]
    have hred : reduced (q:ℤ) p = ((3*(p*q*(q-p))*f:ℕ):ℤ) := by
      simp only [reduced,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hpq,hg];ring
    have hprod : X (q:ℤ) p * Y (q:ℤ) p * (X (q:ℤ) p-Y (q:ℤ) p) = ((y*x*(x-y):ℕ):ℤ) := by
      simp only [Nat.cast_mul,Nat.cast_sub hyx.le,hxcast,hycast];ring
    have hn : reduced (q:ℤ) p ≠ 0 := by
      intro he
      have hh := support_factor (q:ℤ) (p:ℤ)
      rw [he,zero_mul,hprod] at hh
      have hpos : 0 < y*x*(x-y) := by change 0<y at hy; change y<x at hyx; exact Nat.mul_pos (Nat.mul_pos hy (by omega)) (by omega)
      omega
    have hrad := radical_support (q:ℤ) (p:ℤ) hn
    rw [hprod,hred] at hrad
    simp only [Int.natAbs_natCast] at hrad
    have hf : 0<f := by rw [hred] at hn; contrapose! hn; simp [show f=0 by omega]
    have hq2 := Nat.pow_le_pow_left hpq 2
    have hqp2 : q*p ≤ q^2 := by simpa [pow_two] using Nat.mul_le_mul_left q hpq
    have hsc : (si q p)^3 ≤ (q^3)^3 := Nat.pow_le_pow_left (hst'.trans hhi) _
    have htc := Nat.pow_le_pow_left hhi 3
    have h32 : 2*(si q p)^3+(ti q p)^3 ≤ 3*q^9 := by change (ti q p)^3≤(q^3)^3 at htc; rw [← pow_mul] at hsc htc; norm_num1 at hsc htc; omega
    have hx12 : x-y ≤ 3*q^12 := calc
      _ ≤ x := Nat.sub_le .. 
      _ ≤ 3*(ti q p)^4 := hxup
      _ ≤ 3*(q^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi 4)
      _ = _ := by ring
    have hfub : f ≤ 81*q^29 := calc
      _ ≤ (3*q^2)*(3*q^9)*q^3*(3*q^12)*(3*q^3) := by
        dsimp only [f]; gcongr <;> omega
      _ = _ := by ring
    have rm (a b : ℕ) : radical (a*b) ≤ radical a*radical b :=
      Nat.le_of_dvd (by positivity) radical_mul_dvd
    change radical (y*x*(x-y)) ≤ _
    rw [hrad]
    calc
      _ ≤ (radical 3*radical (p*q*(q-p)))*radical f :=
        (rm ..).trans (Nat.mul_le_mul_right _ (rm ..))
      _ ≤ (3*SquareSlice.rad p q)*(81*q^29) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr (by decide))) ((Nat.radical_le_self_iff.mpr hf.ne').trans hfub)
      _ ≤ _ := by nlinarith only [Nat.zero_le (q^29*SquareSlice.rad p q)]

private theorem ordered (test : Criterion) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0<a → a≤b → a+b=c → a.Coprime b →
      (c:ℝ) ≤ K*((radical (a*b*c):ℕ):ℝ)^(1+ε) := by
  let δ := ε/(96*(1+ε))
  have hd : 0<δ := by dsimp [δ];positivity
  obtain ⟨K0,h⟩ := test δ hd
  let K := max 1 K0
  have hK : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let M := 163840000*K*(3:ℝ)^δ
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨M^(1+ε),fun a b c ha hab hs hcp => ?_⟩
  obtain ⟨p,q,hp,hh,hcp',h3,hc8,hq8,hr⟩ := SquareSlice.first ha hab hs hcp
  obtain ⟨x,y,z,hy,hxy,hprim,hD,hroot,hlo,hxu,hr'⟩ := output hp hh hcp' h3
  have htest := h x y z hy hxy hprim hD hroot
  let R := radical (a*b*c)
  have hc : 0 < (c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hR : 0 < (R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have x96 : x ≤ 3*c^96 := calc
    _ ≤ 3*q^12 := hxu
    _ ≤ 3*(c^8)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq8 _)
    _ = _ := by ring
  have hrad : SquareSlice.rad y x ≤ 40000*q^29*R*c^7 := calc
    _ ≤ 5000*q^29*SquareSlice.rad p q := hr'
    _ ≤ 5000*q^29*(8*R*c^7) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring
  have he : (q:ℝ) ≤ 40960000*K*(R:ℝ)*(c:ℝ)^7*(3*(c:ℝ)^96)^δ := by
    apply (mul_le_mul_iff_left₀ (pow_pos hq 29)).mp
    calc
      _ = (q:ℝ)^30 := by ring
      _ ≤ 1024*((x:ℝ)*(z:ℝ)) := by exact_mod_cast hlo
      _ ≤ 1024*(K0*(SquareSlice.rad y x:ℝ)*(x:ℝ)^δ) := by gcongr
      _ ≤ 1024*(K*(40000*(q:ℝ)^29*(R:ℝ)*(c:ℝ)^7)*(3*(c:ℝ)^96)^δ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right 1 K0) (by positivity)) (by positivity))
        gcongr
        · exact_mod_cast hrad
        · exact_mod_cast x96
      _ = _ := by ring
  have hc1 : (c:ℝ) ≤ M*(R:ℝ)*((c:ℝ)^96)^δ := by
    apply (mul_le_mul_iff_left₀ (pow_pos hc 7)).mp
    calc
      _ = (c:ℝ)^8 := by ring
      _ ≤ 4*(q:ℝ) := by exact_mod_cast hc8
      _ ≤ 4*(40960000*K*(R:ℝ)*(c:ℝ)^7*(3*(c:ℝ)^96)^δ) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp [M]; ring
  have hl := Real.log_le_log hc hc1
  rw [Real.log_mul (mul_pos hM hR).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity),Real.log_pow,Real.log_mul hM.ne' hR.ne'] at hl
  have heq : (1+ε)*(96*δ)=ε := by dsimp [δ];field_simp
  have h2 := mul_le_mul_of_nonneg_left hl (by linarith : 0≤1+ε)
  norm_num1 at h2
  have hh : (1+ε)*(96*δ)*Real.log c=ε*Real.log c := by rw [heq]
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

end RationalSlice.Transfer
#print axioms RationalSlice.Transfer.of_abc
#print axioms RationalSlice.Transfer.intermediate

#print axioms RationalSlice.Transfer.output
#print axioms RationalSlice.Transfer.classicalABC_iff
