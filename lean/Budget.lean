import Cubic

namespace SourceBudget
open UniqueFactorizationMonoid

def Criterion : Prop := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, 0<K ∧ ∀ a b c : ℕ,
  0<a → 0<b → a.Coprime b → a+b=c →
  (c:ℝ)^3 ≤ K*((radical (a*b*c)*radical (Cubic.C c a):ℕ):ℝ)^(1+ε)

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

theorem of_abc (abc : Iut.ClassicalABC) : Criterion := by
  intro ε he
  let δ := ε/(1+ε)
  obtain ⟨K0,hs⟩ := Cubic.criterion_of_abc abc (3*δ) (by dsimp [δ];positivity)
  let K := max 1 K0
  have hk : 0<K := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨K^(1+ε),Real.rpow_pos_of_pos hk _,?_⟩
  intro a b c ha hb hab hc
  have hac : a<c := by omega
  have hcp : c.Coprime a := by simpa [←hc] using hab.symm
  have hp : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hd : 0<Cubic.D c a := by
    dsimp [Cubic.D]; have := Nat.pow_lt_pow_left hac (by decide : 3 ≠ 0); omega
  have hz : 0<Cubic.Z c a := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide,hd.ne'⟩)
  have hcq : c^2 ≤ Cubic.C c a := by dsimp [Cubic.C];omega
  have hex : Cubic.excess c a * radical (Cubic.C c a)= Cubic.C c a :=
    Nat.div_mul_cancel radical_dvd_self
  have hnum : c^3 ≤ (c*Cubic.excess c a*Cubic.Z c a)*radical (Cubic.C c a) := calc
    c^3 = c*c^2 := by ring
    _ ≤ c*Cubic.C c a := Nat.mul_le_mul_left _ hcq
    _ = (c*Cubic.excess c a*1)*radical (Cubic.C c a) := by simp only [mul_one,mul_assoc,hex]
    _ ≤ _ := by gcongr;omega
  have hR : Cubic.R c a=radical (a*b*c) := by
    dsimp [Cubic.R];rw [show c-a=b by omega]; congr 1;ring
  have hh := hs c a ha hac hcp
  rw [hR] at hh
  apply convert_loss (pow_pos hp _) (by positivity) hk he
  calc
    (c:ℝ)^3 ≤ ((c*Cubic.excess c a*Cubic.Z c a:ℕ):ℝ)*(radical (Cubic.C c a):ℕ) := by exact_mod_cast hnum
    _ ≤ (K0*(radical (a*b*c):ℕ)*(c:ℝ)^(3*δ))*(radical (Cubic.C c a):ℕ) := by gcongr
    _ ≤ (K*(radical (a*b*c):ℕ)*(c:ℝ)^(3*δ))*(radical (Cubic.C c a):ℕ) := by gcongr;exact le_max_right _ _
    _ = _ := by push_cast;rw [←Real.rpow_natCast_mul hp.le]; dsimp [δ];ring

theorem to_abc (test : Criterion) : Iut.ClassicalABC := by
  intro ε he
  let δ := (ε/(1+ε))/5
  have hd : 0<δ := by dsimp [δ];positivity
  obtain ⟨K,hk,hs⟩ := test δ hd
  let M := K*3*(3:ℝ)^δ
  have hm : 0<M := by dsimp [M];positivity
  refine ⟨M^(1+ε),?_⟩
  intro a b c ha hb hab hc
  have hp : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  let R := radical (a*b*c)
  let Q := radical (Cubic.C c a)
  have hr : 0<(R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have hq : 0<(Q:ℝ) := by exact_mod_cast Nat.radical_pos _
  have hac : a ≤ c := by omega
  have hbc : b ≤ c := by omega
  have rq : Q ≤ 3*c^2 := calc
    _ ≤ Cubic.C c a := Nat.radical_le_self_iff.mpr (by dsimp [Cubic.C];positivity)
    _ ≤ c^2+c*c+c^2 := by dsimp [Cubic.C];gcongr
    _ = _ := by ring
  have hcn : 0<c := by omega
  have rr : R ≤ c^3 := calc
    _ ≤ a*b*c := Nat.radical_le_self_iff.mpr (by positivity)
    _ ≤ c*c*c := by gcongr
    _ = _ := by ring
  have small : (R:ℝ)*Q ≤ 3*(c:ℝ)^5 := by
    calc
      _ ≤ (c:ℝ)^3*(3*(c:ℝ)^2) := mul_le_mul (by exact_mod_cast rr) (by exact_mod_cast rq) hq.le (by positivity)
      _ = _ := by ring
  have h := hs a b c ha hb hab hc
  change (c:ℝ)^3 ≤ K*((R*Q:ℕ):ℝ)^(1+δ) at h
  push_cast at h
  rw [Real.rpow_add (mul_pos hr hq),Real.rpow_one] at h
  apply convert_loss hp hr hm he
  apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
  calc
    (c:ℝ)*c^2 = (c:ℝ)^3 := by ring
    _ ≤ _ := h
    _ ≤ K*((R:ℝ)*(3*(c:ℝ)^2)*(3*(c:ℝ)^5)^δ) := by
      gcongr
      exact_mod_cast rq
    _ = _ := by dsimp [M];rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hp.le]
                norm_num1
                rw [show (5:ℝ)*δ=ε/(1+ε) by dsimp [δ];ring];ring

theorem classicalABC_iff : Iut.ClassicalABC ↔ Criterion := ⟨of_abc,to_abc⟩
end SourceBudget
#print axioms SourceBudget.classicalABC_iff
