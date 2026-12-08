import Iut.Abc.Classical
import Mathlib

namespace Cubic
open Iut UniqueFactorizationMonoid

def C (u v : ℕ) := u^2+u*v+v^2
def D (u v : ℕ) := 4*u^3-v^3
def W (u v : ℕ) := u^3+2*v^3
def X (u v : ℕ) := 2*(u^3-v^3)
def Y (u v : ℕ) := 3*(u^2*v)
noncomputable def R (u v : ℕ) := radical (u*v*(u-v))
noncomputable def excess (u v : ℕ) := C u v / radical (C u v)
def Z (u v : ℕ) := Nat.floorRoot 2 (D u v)

theorem identity {u v : ℕ} (h : v ≤ u) :
    X u v ^3 + 2*Y u v ^3 = 2*W u v ^2*D u v := by
  dsimp [X,Y,W,D]
  have hh := Nat.pow_le_pow_left h 3
  have hh' : v^3 ≤ 4*u^3 := by omega
  zify [hh,hh']; ring

private theorem radmul (x y : ℕ) : radical (x*y) ≤ radical x*radical y :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

private theorem square_times_rad {z n : ℕ} (hn : 0<n) (hd : z^2 ∣ n) :
    z * radical n ≤ n := by
  obtain ⟨d,rfl⟩ := hd
  have hz : z ≠ 0 := by intro hh; simp [hh] at hn
  have hd : d ≠ 0 := by intro hh; simp [hh] at hn
  have hzd : 0 < z*d := by positivity
  have hh : z^2*d ∣ (z*d)^2 := ⟨d, by ring⟩
  have hr := Nat.le_of_dvd (Nat.radical_pos ((z*d)^2)) (radical_dvd_radical hh (by positivity))
  rw [radical_pow _ (by decide : 2 ≠ 0)] at hr
  exact (Nat.mul_le_mul_left z (hr.trans (Nat.radical_le_self_iff.mpr hzd.ne'))).trans_eq (by ring)

theorem linear_factor {u v : ℕ} (h : v ≤ u) :
    u^3-v^3 = (u-v)*C u v := by dsimp [C]; zify [h,Nat.pow_le_pow_left h 3]; ring

private theorem arithmetic {u v : ℕ} (hv : 0 < v) (hu : v < u) (hp : u.Coprime v) :
    (X u v ^3).gcd (2*Y u v ^3) ≤ 432 ∧
    radical ((X u v)^3*(2*Y u v ^3)) ≤ 12*R u v*radical (C u v) := by
  have hup : 0 < u := by omega
  have hpow := Nat.pow_le_pow_left hu.le 3
  have hd : 0 < u^3-v^3 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hu (by decide))
  have cp : (u^3-v^3).Coprime (u^2*v) := by
    have hh := (hp.pow_left 3).pow_right 3
    apply Nat.Coprime.mul_right
    · exact (((Nat.coprime_self_sub_left hpow).mpr hh.symm).of_dvd_right
        (dvd_pow_self u (by decide : 3 ≠ 0))).pow_right _
    · exact ((Nat.coprime_sub_self_left hpow).mpr hh).of_dvd_right (dvd_pow_self v (by decide : 3 ≠ 0))
  constructor
  · let g := (X u v ^3).gcd (2*Y u v ^3)
    have h1 : g ∣ 432*(u^3-v^3)^3 := (Nat.gcd_dvd_left _ _).trans ⟨54, by dsimp [X]; ring⟩
    have h2 : g ∣ 432*(u^2*v)^3 := (Nat.gcd_dvd_right _ _).trans ⟨8, by dsimp [Y]; ring⟩
    have hh := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left,((cp.pow_left 3).pow_right 3).gcd_eq_one,mul_one] at hh
    exact Nat.le_of_dvd (by decide) hh
  · let A := u*v*(u-v)
    have hA : 0<A := by dsimp [A]; exact Nat.mul_pos (Nat.mul_pos hup hv) (Nat.sub_pos_of_lt hu)
    have hC : 0<C u v := by dsimp [C]; positivity
    have hraw : X u v * Y u v ∣ (6*A*C u v)^2 := by
      refine ⟨6*v*(u-v)*C u v,?_⟩
      dsimp [X,Y,A]
      rw [linear_factor hu.le]; ring
    have hh := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical hraw (by positivity))
    rw [radical_pow _ (by decide : 2 ≠ 0)] at hh
    rw [show (X u v)^3*(2*Y u v ^3) = 2*(X u v*Y u v)^3 by ring]
    calc
      _ ≤ radical 2 * radical ((X u v*Y u v)^3) := radmul .. 
      _ ≤ 2*(radical (6*A*C u v)) := Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (by decide))
        (by simpa only [radical_pow _ (by decide : 3 ≠ 0)] using hh)
      _ ≤ 2*((radical 6*radical A)*radical (C u v)) :=
        Nat.mul_le_mul_left _ ((radmul ..).trans (Nat.mul_le_mul_right _ (radmul ..)))
      _ ≤ 2*((6*radical A)*radical (C u v)) := by gcongr; exact Nat.radical_le_self_iff.mpr (by decide)
      _ = _ := by dsimp [A,R]; ring

private theorem height_loss (abc : Iut.ClassicalABC) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    ((m+n:ℕ):ℝ) ≤ K*(m.gcd n:ℕ)*(radical (m*n):ℕ)*(radical (m+n):ℕ)*((m+n:ℕ):ℝ)^(3*δ) := by
  obtain ⟨K0,hK0⟩ := abc δ hd
  let K := max 1 K0
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨K,hK,?_⟩
  intro m n hm hn
  let g := m.gcd n
  let i := m/g
  let j := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hi : g*i=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hj : g*j=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hip : 0 < i := Nat.div_pos (Nat.gcd_le_left n hm) hg
  have hjp : 0 < j := Nat.div_pos (Nat.gcd_le_right m hn) hg
  let w := m+n
  have hw : 0 < w := by dsimp [w]; omega
  have hwg : g*(i+j)=w := by rw [Nat.mul_add,hi,hj]
  let d := radical (i*j*(i+j))
  have dd : i*j*(i+j) ∣ m*n*w := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul ⟨g,by rw [← hi,mul_comm]⟩ ⟨g,by rw [← hj,mul_comm]⟩)
    ⟨g,by rw [← hwg,mul_comm]⟩
  have hD : d ≤ radical (m*n)*radical w :=
    (Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical dd (by positivity))).trans (radmul ..)
  have hd3 : d ≤ w^3 := by
    have hij : i+j ≤ w := by rw [← hwg]; exact Nat.le_mul_of_pos_left _ hg
    calc
      d ≤ i*j*(i+j) := Nat.radical_le_self_iff.mpr (by positivity)
      _ ≤ w*w*w := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hij
      _ = _ := by ring
  have hab := hK0 i j (i+j) hip hjp (Nat.coprime_div_gcd_div_gcd hg) rfl
  have hscale : (w:ℝ)=(g:ℝ)*((i+j:ℕ):ℝ) := by exact_mod_cast hwg.symm
  have hsplit : (d:ℝ)^(1+δ)=(d:ℝ)*(d:ℝ)^δ := by
    rw [Real.rpow_add (by exact_mod_cast Nat.radical_pos _)]; simp
  change (w:ℝ) ≤ K*(g:ℝ)*(radical (m*n):ℕ)*(radical w:ℕ)*(w:ℝ)^(3*δ)
  calc
    _ ≤ (g:ℝ)*(K*((d:ℝ)*(d:ℝ)^δ)) := by
      rw [hscale,← hsplit]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hab.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by positivity) _))
    _ ≤ (g:ℝ)*(K*((((radical (m*n):ℕ):ℝ)*(radical w:ℕ))*((w:ℝ)^3)^δ)) := by
      gcongr
      · exact_mod_cast hD
      · exact_mod_cast hd3
    _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; push_cast; ring

def Criterion : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ u v : ℕ, 0 < v → v < u → u.Coprime v →
    ((u*excess u v*Z u v:ℕ):ℝ) ≤ K*(R u v:ℝ)*(u:ℝ)^ε

theorem criterion_of_abc (abc : Iut.ClassicalABC) : Criterion := by
  intro ε hε
  let δ := ε/27
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,habc⟩ := height_loss abc δ hd
  refine ⟨15552*K*(72:ℝ)^(3*δ),?_⟩
  intro u v hv hu hp
  let x := X u v ^3
  let y := 2*Y u v ^3
  let N := x+y
  let A := C u v
  let b := D u v
  let w := W u v
  let e := excess u v
  let z := Z u v
  let r := R u v
  have hup : 0 < u := by omega
  have hh := Nat.pow_le_pow_left hu.le 3
  have hdiff : 0 < u^3-v^3 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hu (by decide))
  have hx : 0 < x := by dsimp [x,X]; positivity
  have hy : 0 < y := by dsimp [y,Y]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hw : 0 < w := by dsimp [w,W]; positivity
  have hb : 0 < b := by dsimp [b,D]; omega
  have hid : N = 2*w^2*b := identity hu.le
  have hscale : u*A ≤ 3*w := by
    have hh2 := Nat.pow_le_pow_left hu.le 2
    have h1 := Nat.mul_le_mul_left u hu.le
    have hA : A ≤ 3*u^2 := by dsimp [A,C]; nlinarith only [hh2,h1]
    have h2 := Nat.mul_le_mul_left u hA
    exact h2.trans ((show u*(3*u^2)=3*u^3 by ring).le.trans (Nat.mul_le_mul_left 3 (Nat.le_add_right ..)))
  have hsize : N ≤ 72*u^9 := by
    have h1 : w ≤ 3*u^3 := by dsimp [w,W]; omega
    have h2 : b ≤ 4*u^3 := Nat.sub_le .. 
    rw [hid]
    calc
      _ ≤ 2*(3*u^3)^2*(4*u^3) := by gcongr
      _ = _ := by ring
  have hradN : radical N ≤ 2*w*radical b := by
    rw [hid]
    calc
      _ ≤ radical (2*w^2)*radical b := radmul .. 
      _ ≤ (radical 2 *radical (w^2))*radical b := Nat.mul_le_mul_right _ (radmul ..)
      _ ≤ _ := by rw [radical_pow _ (by decide : 2 ≠ 0)]
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (by decide)) (Nat.radical_le_self_iff.mpr hw.ne'))
  have hZ := square_times_rad hb (show z^2 ∣ b from Nat.floorRoot_pow_dvd)
  have he : e*radical A=A := Nat.div_mul_cancel radical_dvd_self
  have hclear : u*e*z*radical A*radical N ≤ 3*N := by
    calc
      _ = (u*A)*z*radical N := by linear_combination u*z*radical N*he
      _ ≤ (3*w)*z*(2*w*radical b) := by gcongr
      _ = (6*w^2)*(z*radical b) := by ring
      _ ≤ (6*w^2)*b := Nat.mul_le_mul_left _ hZ
      _ = _ := by rw [hid]; ring
  obtain ⟨hg,hr⟩ := arithmetic hv hu hp
  have hbound := habc x y hx hy
  have h1 : (N:ℝ) ≤ K*432*(12*(r:ℝ)*(radical A:ℕ))*(radical N:ℕ)*(N:ℝ)^(3*δ) := by
    apply hbound.trans
    gcongr
    · dsimp [x,y]; exact_mod_cast hg
    · dsimp [x,y,r,A]; exact_mod_cast hr
  have hpN : 0 < (N:ℝ) := by exact_mod_cast hN
  change ((u*e*z:ℕ):ℝ) ≤ _*(r:ℝ)*(u:ℝ)^ε
  apply (mul_le_mul_iff_left₀ hpN).mp
  calc
    _ ≤ ((u*e*z:ℕ):ℝ)*(K*432*(12*(r:ℝ)*(radical A:ℕ))*(radical N:ℕ)*(N:ℝ)^(3*δ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (5184*K*(r:ℝ)*(N:ℝ)^(3*δ))*((u*e*z*radical A*radical N:ℕ):ℝ) := by push_cast; ring
    _ ≤ (5184*K*(r:ℝ)*(N:ℝ)^(3*δ))*(3*(N:ℝ)) := by gcongr; exact_mod_cast hclear
    _ ≤ (5184*K*(r:ℝ)*(72*(u:ℝ)^9)^(3*δ))*(3*(N:ℝ)) := by gcongr; exact_mod_cast hsize
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by positivity)]
      norm_num1
      rw [show (9:ℝ)*(3*δ)=ε by dsimp [δ]; ring]
      ring

theorem abc_of_criterion (test : Criterion) : Iut.ClassicalABC := by
  intro ε hε
  let η := ε/(1+ε)
  have he : 0 < η := by dsimp [η]; positivity
  obtain ⟨K0,hs⟩ := test η he
  let K := max 1 K0
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨K^(1+ε),fun a b c ha hb hab hc => ?_⟩
  have hac : a < c := by omega
  have hcp : c.Coprime a := by simpa [← hc] using hab.symm
  have hA : 0 < C c a := by dsimp [C]; positivity
  have hD : 0 < D c a := by dsimp [D]; have := Nat.pow_lt_pow_left hac (by decide : 3 ≠ 0); omega
  have hE : 0 < excess c a := Nat.div_pos (Nat.radical_le_self_iff.mpr hA.ne') (Nat.radical_pos _)
  have hZ : 0 < Z c a := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide,hD.ne'⟩)
  have hlo : c ≤ c*excess c a*Z c a :=
    (Nat.le_mul_of_pos_right _ hE).trans (Nat.le_mul_of_pos_right _ hZ)
  let r := radical (a*b*c)
  have hr : R c a=r := by dsimp [R,r]; rw [show c-a=b by omega]; congr 1; ring
  have h := hs c a ha hac hcp
  rw [hr] at h
  have hp : 0 < (c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hrp : 0 < (r:ℝ) := by exact_mod_cast Nat.radical_pos _
  have h1 : (c:ℝ) ≤ K*(r:ℝ)*(c:ℝ)^η := calc
    _ ≤ _ := by exact_mod_cast hlo
    _ ≤ _ := h
    _ ≤ _ := by gcongr; exact le_max_right _ _
  have hl := Real.log_le_log hp h1
  rw [Real.log_mul (mul_pos hK hrp).ne' (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hp,Real.log_mul hK.ne' hrp.ne'] at hl
  have heq : (1+ε)*η = ε := by dsimp [η]; field_simp
  have h2 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1+ε)
  have hh : (1+ε)*η*Real.log c = ε*Real.log c := by rw [heq]
  change (c:ℝ) ≤ K^(1+ε)*(r:ℝ)^(1+ε)
  rw [← Real.log_le_log_iff hp (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hrp _)),
    Real.log_mul (Real.rpow_pos_of_pos hK _).ne' (Real.rpow_pos_of_pos hrp _).ne',
    Real.log_rpow hK, Real.log_rpow hrp]
  linarith only [h2,hh]

theorem classicalABC_iff : Iut.ClassicalABC ↔ Criterion := ⟨criterion_of_abc,abc_of_criterion⟩
end Cubic

#print axioms Cubic.identity
#print axioms Cubic.classicalABC_iff
