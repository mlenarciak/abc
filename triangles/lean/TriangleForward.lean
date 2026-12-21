import Iut.Abc.Classical
import Mathlib
namespace TriangleForward
open UniqueFactorizationMonoid
private theorem radmul (x y : ℕ) : radical (x*y) ≤ radical x*radical y :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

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

private theorem convert_loss {X R K ε : ℝ} (hx : 0<X) (hr : 0<R) (hk : 0<K)
    (he : 0<ε) (h : X ≤ K*R*X^(ε/(1+ε))) : X ≤ K^(1+ε)*R^(1+ε) := by
  have hh := Real.log_le_log hx h
  rw [Real.log_mul (mul_pos hk hr).ne' (Real.rpow_pos_of_pos hx _).ne',
    Real.log_rpow hx,Real.log_mul hk.ne' hr.ne'] at hh
  rw [←Real.log_le_log_iff hx (mul_pos (Real.rpow_pos_of_pos hk _) (Real.rpow_pos_of_pos hr _)),
      Real.log_mul (Real.rpow_pos_of_pos hk _).ne' (Real.rpow_pos_of_pos hr _).ne',
      Real.log_rpow hk,Real.log_rpow hr]
  have h1 := mul_le_mul_of_nonneg_left hh (show 0≤1+ε by linarith)
  have heq : (1+ε)*(ε/(1+ε))*Real.log X=ε*Real.log X := by field_simp
  nlinarith only [h1,heq]

def Q (u v : ℕ) := u^2+u*v+v^2
def G (u v : ℕ) := u*v*(u+v)
def Z (u v : ℕ) := (v-u)*(2*u+v)*(u+2*v)

theorem identity {u v : ℕ} (h : u≤v) :
    27*(G u v)^2+(Z u v)^2=4*(Q u v)^3 := by
  dsimp [Q,G,Z]; zify [h]; ring

theorem coprime {u v : ℕ} (h : u.Coprime v) : (Q u v).Coprime (G u v) := by
  apply Nat.coprime_of_dvd
  intro p hp hQ hG
  letI : Fact p.Prime := ⟨hp⟩
  have H := (ZMod.natCast_eq_zero_iff ..).2 hQ
  have H' := (ZMod.natCast_eq_zero_iff ..).2 hG
  simp only [Q,G,Nat.cast_mul,Nat.cast_pow,Nat.cast_add] at H H'
  have sep : ¬((u:ZMod p)=0 ∧ (v:ZMod p)=0) := by
    rintro ⟨a,b⟩
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff ..).1 a)
      ((ZMod.natCast_eq_zero_iff ..).1 b) h
  rcases mul_eq_zero.mp H' with huv|hs
  · rcases mul_eq_zero.mp huv with hu|hv
    · exact sep ⟨hu,by simpa [hu] using H⟩
    · exact sep ⟨by simpa [hv] using H,hv⟩
  · have he : (u:ZMod p)= -(v:ZMod p) := eq_neg_of_add_eq_zero_left hs
    have hz : (v:ZMod p)^2=0 := by rw [he] at H;linear_combination H
    have hv : (v:ZMod p)=0 := by simpa using hz
    exact sep ⟨by simpa [hv] using he,hv⟩

private theorem bounds {u v k : ℕ} (hu : 0<u) (hv : u<v) (hcop : u.Coprime v)
    (hs : Q u v=k*k) :
    (0 < 27*(G u v)^2) ∧ (0 < (Z u v)^2) ∧
    ((u+v)^6 ≤ 2*(27*(G u v)^2+(Z u v)^2)) ∧
    (27*(G u v)^2+(Z u v)^2 ≤ 4*(u+v)^6) ∧
    ((27*(G u v)^2).gcd ((Z u v)^2) ≤ 108) ∧
    radical ((27*(G u v)^2)*(Z u v)^2)*radical (27*(G u v)^2+(Z u v)^2)
      ≤ 864*radical (G u v)*(u+v)^4 := by
  have hvp : 0<v := by omega
  have hcp : 0<u+v := by omega
  have hz : 0<Z u v := by unfold Z; have := Nat.sub_pos_of_lt hv;positivity
  have hg : 0<G u v := by unfold G;positivity
  have hq : 0<Q u v := by unfold Q;positivity
  have hk : 0<k := by by_contra! h;simp [show k=0 by omega] at hs;omega
  have qu : Q u v≤(u+v)^2 := by dsimp [Q];nlinarith
  have ql : (u+v)^2≤2*Q u v := by dsimp [Q];nlinarith
  have kl : k≤u+v := by rw [hs] at qu; nlinarith
  have zl : Z u v≤8*(u+v)^3 := calc
    _ ≤ (2*(u+v))*(2*(u+v))*(2*(u+v)) := by dsimp [Z];gcongr <;> omega
    _ = _ := by ring
  have hI := identity hv.le
  refine ⟨by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [hI];have hh := Nat.pow_le_pow_left ql 3; nlinarith only [hh]
  · rw [hI];have hh := Nat.pow_le_pow_left qu 3; nlinarith only [hh]
  · let d := (27*(G u v)^2).gcd ((Z u v)^2)
    have h1 : d ∣ 108*(G u v)^2 := (Nat.gcd_dvd_left ..).trans ⟨4,by ring⟩
    have ha : d ∣ 4*(Q u v)^3 := hI ▸ dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    have h2 : d ∣ 108*(Q u v)^3 := ha.trans ⟨27,by ring⟩
    have hh := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left,(((coprime hcop).symm.pow_left 2).pow_right 3).gcd_eq_one,mul_one] at hh
    exact Nat.le_of_dvd (by decide) hh
  · rw [hI,show 27*(G u v)^2*(Z u v)^2=27*(G u v*Z u v)^2 by ring]
    have h₁ : radical (27*(G u v*Z u v)^2) ≤ 27*(radical (G u v)*Z u v) := calc
      _ ≤ radical 27*radical ((G u v*Z u v)^2) := radmul ..
      _ ≤ 27*(radical (G u v)*Z u v) := by
        rw [radical_pow _ (by decide : 2≠0)]
        apply Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (by decide))
        exact (radmul ..).trans (Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hz.ne'))
    have h₂ : radical (4*(Q u v)^3)≤4*k := calc
      _ ≤ radical 4*radical ((Q u v)^3) := radmul ..
      _ ≤ 4*k := by
        rw [radical_pow _ (by decide : 3≠0),hs,←pow_two,radical_pow _ (by decide : 2≠0)]
        exact Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (by decide)) (Nat.radical_le_self_iff.mpr hk.ne')
    calc
      _ ≤ (27*(radical (G u v)*Z u v))*(4*k) := Nat.mul_le_mul h₁ h₂
      _ ≤ (27*(radical (G u v)*(8*(u+v)^3)))*(4*(u+v)) := by gcongr
      _ = _ := by ring

def Criterion := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, 0<K ∧ ∀ u v : ℕ,
    0<u → 0<v → u.Coprime v → IsSquare (Q u v) →
    ((u+v:ℕ):ℝ)^2 ≤ K*((radical (G u v):ℕ):ℝ)^(1+ε)

theorem of_abc (abc : Iut.ClassicalABC) : Criterion := by
  intro ε he
  let η := ε/(1+ε)
  let δ := η/9
  obtain ⟨K,hK,hs⟩ := height_loss abc δ (by dsimp [δ,η];positivity)
  let M := 2*K*108*864*(4:ℝ)^(3*δ)
  have hm : 0<M := by dsimp [M];positivity
  refine ⟨M^(1+ε),Real.rpow_pos_of_pos hm _,?_⟩
  intro u v hu hv hc hsq
  wlog huv : u≤v generalizing u v
  · have H := this v u hv hu hc.symm (by simpa [Q,add_assoc,add_comm,add_left_comm,mul_comm] using hsq) (by omega)
    simpa [G,Nat.mul_comm v u,Nat.add_comm v u] using H
  obtain ⟨k,hk⟩ := hsq
  have hn : u ≠ v := by
    rintro rfl
    have hu1 : u=1 := by simpa using hc
    subst u
    norm_num [Q] at hk
    have : k≤1 ∨ 2≤k := by omega
    rcases this with H|H <;> nlinarith
  obtain ⟨hm0,hn0,hlo,hhi,hg,hr⟩ := bounds hu (lt_of_le_of_ne huv hn) hc hk
  let c := u+v 
  let m := 27*(G u v)^2 
  let n := (Z u v)^2 
  let r := radical (G u v)
  have hcp : 0<(c:ℝ) := by dsimp [c];positivity
  have hrp : 0<(r:ℝ) := by exact_mod_cast Nat.radical_pos _
  have H := hs m n hm0 hn0
  have aux : (c:ℝ)^6 ≤ M*(r:ℝ)*(c:ℝ)^(2*η) * (c:ℝ)^4 := calc
    _ ≤ 2*((m+n:ℕ):ℝ) := by exact_mod_cast hlo
    _ ≤ 2*(K*(m.gcd n:ℕ)*(radical (m*n):ℕ)*(radical (m+n):ℕ)*((m+n:ℕ):ℝ)^(3*δ)) :=
      mul_le_mul_of_nonneg_left H (by norm_num)
    _ = 2*K*(m.gcd n:ℕ)*((radical (m*n)*radical (m+n):ℕ):ℝ)*((m+n:ℕ):ℝ)^(3*δ) := by push_cast;ring
    _ ≤ 2*K*108*(864*(r:ℝ)*(c:ℝ)^4)*(4*(c:ℝ)^6)^(3*δ) := by
      have hd : 0≤3*δ := by dsimp [δ,η];positivity
      gcongr
      · exact_mod_cast hg
      · exact_mod_cast hr
      · exact_mod_cast hhi
    _ = _ := by
      dsimp only [M];rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hcp.le]
      norm_num1;rw [show (6:ℝ)*(3*δ)=2*η by dsimp [δ]; ring];ring
  apply convert_loss (pow_pos hcp 2) hrp hm he
  apply (mul_le_mul_iff_left₀ (pow_pos hcp 4)).mp
  calc
    (c:ℝ)^2*c^4 = (c:ℝ)^6 := by ring
    _ ≤ _ := aux
    _ = _ := by rw [←Real.rpow_natCast_mul hcp.le];rfl

end TriangleForward
#print axioms TriangleForward.identity
#print axioms TriangleForward.coprime
#print axioms TriangleForward.of_abc
