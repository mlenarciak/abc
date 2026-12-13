import Iut.Abc.Classical
import Mathlib.Tactic

namespace ABCFanout.PowerPairs
open UniqueFactorizationMonoid Iut

def cofactor (c u m : ℕ) := ∑ i ∈ Finset.range m, u^i*c^(m-1-i)

theorem cofactor_mul {c u : ℕ} (h : u≤c) (m : ℕ) :
    cofactor c u m * (c-u)=c^m-u^m := geom_sum₂_mul_of_le h m

theorem cofactor_div {c u : ℕ} (h : u<c) (m : ℕ) :
    (c^m-u^m)/(c-u)=cofactor c u m := by
  rw [←cofactor_mul h.le, Nat.mul_div_cancel _ (by omega)]

theorem cofactor_bound {c u : ℕ} (h : u≤c) (m : ℕ) :
    cofactor c u m ≤ m*c^(m-1) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range m, c^(m-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have idx := Finset.mem_range.mp hi
      calc
        _ ≤ c^i*c^(m-1-i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h i)
        _ = _ := by rw [←pow_add]; congr 1; omega
    _ = _ := by simp

theorem powered_primitive {c u m : ℕ} (h : u<c) (hu : 0<u)
    (cp : u.Coprime c) (hm : 0<m) :
    0<u^m ∧ 0<c^m-u^m ∧ (u^m).Coprime (c^m-u^m) ∧ u^m+(c^m-u^m)=c^m := by
  have lt := Nat.pow_lt_pow_left h hm.ne'
  exact ⟨pow_pos hu _,by omega,(Nat.coprime_sub_self_right lt.le).mpr
    ((cp.pow_left m).pow_right m),by omega⟩

theorem radical_cofactor_bound {c u m : ℕ} (h : u<c) (hu : 0<u) (hm : 0<m) :
    radical (u^m*(c^m-u^m)*c^m) ≤ cofactor c u m*radical (u*(c-u)*c) := by
  have hc : 0<c := by omega
  have lt := Nat.pow_lt_pow_left h hm.ne'
  have dpos : 0<c-u := by omega
  have Qp : 0<cofactor c u m := by
    have H := cofactor_mul h.le m
    by_contra! hq
    have qz : cofactor c u m=0 := by omega
    rw [qz,zero_mul] at H
    omega
  have core : radical ((u*c)^m*(c-u))=radical (u*(c-u)*c) := by
    rw [show u*(c-u)*c=(u*c)*(c-u) by ring]
    apply radical_eq_iff_primeFactors_eq.mpr
    rw [primeFactors_mul_eq_union (pow_ne_zero _ (mul_ne_zero hu.ne' hc.ne')) dpos.ne', primeFactors_mul_eq_union (mul_ne_zero hu.ne' hc.ne') dpos.ne', primeFactors_pow _ hm.ne']
  have e : u^m*(c^m-u^m)*c^m=((u*c)^m*(c-u))*cofactor c u m := by
    rw [←cofactor_mul h.le,mul_pow]; ring
  rw [e]
  have bd := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos ((u*c)^m*(c-u)))
    (Nat.radical_pos (cofactor c u m))) (radical_mul_dvd (a:=(u*c)^m*(c-u)) (b:=cofactor c u m))
  rw [core] at bd
  apply bd.trans
  rw [mul_comm]
  exact Nat.mul_le_mul_right _
    (Nat.radical_le_self_iff.mpr Qp.ne')

theorem radical_bound {c u m : ℕ} (h : u<c) (hu : 0<u) (hm : 0<m) :
    radical (u^m*(c^m-u^m)*c^m) ≤ m*c^(m-1)*radical (u*(c-u)*c) :=
  (radical_cofactor_bound h hu hm).trans (Nat.mul_le_mul_right _ (cofactor_bound h.le m))

theorem cofactor_half {c u m : ℕ} (hu : 0<u) (half : 2*u≤c) (hm : 0<m) :
    cofactor c u m ≤ 2*c^(m-1) := by
  have pos : 0<c-u := by omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = c^m-u^m := cofactor_mul (by omega) m
    _ ≤ c^m := Nat.sub_le _ _
    _ = c^(m-1)*c := by nth_rw 1 [show m=m-1+1 by omega]; rw [pow_succ]
    _ ≤ c^(m-1)*(2*(c-u)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem radical_half {c u m : ℕ} (hu : 0<u) (half : 2*u≤c) (hm : 0<m) :
    radical (u^m*(c^m-u^m)*c^m) ≤ 2*c^(m-1)*radical (u*(c-u)*c) :=
  (radical_cofactor_bound (by omega) hu hm).trans (Nat.mul_le_mul_right _ (cofactor_half hu half hm))

theorem cusp {c u : ℕ} (half : 2*u≤c) (m : ℕ) : 2^m*u^m≤c^m := by
  simpa only [mul_pow] using Nat.pow_le_pow_left half m

/-- Uniform abc bounds on this single fixed degree suffice. -/
def PoweredABC (m : ℕ) : Prop :=
  ∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ u c : ℕ, 0<u → 2*u≤c → u.Coprime c →
    (c:ℝ)^m ≤ K*((radical (u^m*(c^m-u^m)*c^m):ℕ):ℝ)^(1+δ)

theorem classicalABC_of_powered {m : ℕ} (hm : 2≤m) (H : PoweredABC m) : ClassicalABC := by
  intro ε he
  let M : ℝ := m
  have mp : 0<M := by dsimp [M]; exact_mod_cast (show 0<m by omega)
  have mle : 1≤M := by dsimp [M]; exact_mod_cast (show 1≤m by omega)
  let d := M+(M-1)*ε
  have dp : 0<d := add_pos_of_pos_of_nonneg mp (mul_nonneg (by linarith) he.le)
  let δ := ε/d
  let t := d/M
  have dt : 0<δ := div_pos he dp
  have tt : 0<t := div_pos dp mp
  have e1 : (1+δ)*t=1+ε := by dsimp only [δ,t]; field_simp [dp.ne',mp.ne']; dsimp [d]; ring
  have e2 : (M-(M-1)*(1+δ))*t=1 := by dsimp only [δ,t]; field_simp [dp.ne',mp.ne']; dsimp [d]; ring
  obtain ⟨K0,KH⟩ := H δ dt
  let K := max 1 K0
  have kp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := Real.exp (t*(Real.log K+(1+δ)*Real.log 2))
  refine ⟨C,fun a b c ha hb cp hs => ?_⟩
  suffices ordered : ∀ a b : ℕ, 0<a → 0<b → a.Coprime b → a+b=c → a≤b →
      (c:ℝ) ≤ C*((radical (a*b*c):ℕ):ℝ)^(1+ε) by
    rcases le_total a b with hab|hba
    · exact ordered a b ha hb cp hs hab
    · simpa only [Nat.mul_comm b a] using ordered b a hb ha cp.symm (by omega) hba
  intro a b ha hb cp hs hab
  have half : 2*a≤c := by omega
  have hc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have acp : a.Coprime c := by simpa [←hs] using cp
  let R : ℝ := ((radical (a*b*c):ℕ):ℝ)
  let S : ℝ := ((radical (a^m*(c^m-a^m)*c^m):ℕ):ℝ)
  have rp : 0<R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have sp : 0<S := by dsimp [S]; exact_mod_cast Nat.radical_pos _
  have rad := radical_half (m:=m) ha half (by omega)
  rw [show c-a=b by omega] at rad
  have cap : S ≤ 2*(c:ℝ)^(m-1)*R := by dsimp [S,R]; exact_mod_cast rad
  have raw : (c:ℝ)^m ≤ K*(2*(c:ℝ)^(m-1)*R)^(1+δ) := calc
    _ ≤ K0*S^(1+δ) := KH a c ha half acp
    _ ≤ K*S^(1+δ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg sp.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow sp.le cap (by linarith)) kp.le
  have L := Real.log_le_log (pow_pos hc _) raw
  rw [Real.log_pow,Real.log_mul kp.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity),Real.log_mul (by positivity) rp.ne',
    Real.log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ hc.ne'),Real.log_pow,Nat.cast_sub (by omega : 1≤m),
    Nat.cast_one] at L
  change M*Real.log c ≤ _ at L
  change _ ≤ Real.log K+(1+δ)*(Real.log 2+(M-1)*Real.log c+Real.log R) at L
  have balance : (M-(M-1)*(1+δ))*Real.log c ≤ Real.log K+(1+δ)*Real.log 2+(1+δ)*Real.log R := by
    linarith only [L]
  have scaled := mul_le_mul_of_nonneg_right balance tt.le
  rw [mul_right_comm _ (Real.log c),e2,one_mul] at scaled
  have conclusion : Real.log c ≤ t*(Real.log K+(1+δ)*Real.log 2)+(1+ε)*Real.log R := by
    calc
      _ ≤ _ := scaled
      _ = _ := by rw [add_mul,mul_right_comm (1+δ),e1]; ring
  rw [←Real.log_le_log_iff hc (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos rp _)),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos rp _).ne',Real.log_exp,Real.log_rpow rp]
  exact conclusion

#print axioms radical_bound
#print axioms classicalABC_of_powered
end ABCFanout.PowerPairs
