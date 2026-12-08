import PythagoreanABC
import Mathlib.Tactic

namespace ABCFanout.TransferPairs
open UniqueFactorizationMonoid Iut Iut.ProofWork.Pythagorean

def aux (c u : ℤ) := (c+u)*(c^2+u^2)

/-- A single Bezout identity bounds all shared valuations, even at 5. -/
theorem common_aux_dvd_fifteen {d c u v : ℤ} (cp : IsCoprime c u) (hs : u+v=c)
    (hu : d ∣ aux c u) (hv : d ∣ aux c v) : d ∣ 15 := by
  have cop : IsCoprime c (aux c u) := by
    unfold aux
    apply IsCoprime.mul_right
    · simpa [add_comm] using cp.add_mul_left_right 1
    · simpa [sq,add_comm] using (cp.pow_right (n:=2)).add_mul_left_right c
  have dc : IsCoprime d c := by
    obtain ⟨i,hi⟩ := hu
    rw [hi] at cop
    exact cop.symm.of_mul_left_left
  apply (dc.pow_right (n:=5)).dvd_of_dvd_mul_right
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  use (2*u^2-7*c*u+7*c^2)*i+(2*u^2+3*c*u+2*c^2)*j
  have vv : v=c-u := by omega
  unfold aux at hi hj
  rw [vv] at hj
  linear_combination (2*u^2-7*c*u+7*c^2)*hi+(2*u^2+3*c*u+2*c^2)*hj

noncomputable def pairRad (a b c : ℕ) :=
  min (radical a * radical b) (min (radical a * radical c) (radical b * radical c))

theorem pair_cube_le {a b c : ℕ} (cp : a.Coprime b) (eq : a+b=c) :
    pairRad a b c ^ 3 ≤ radical (a*b*c)^2 := by
  have ac : a.Coprime c := by simpa [←eq] using cp
  have bc : b.Coprime c := by simpa [←eq] using cp.symm
  have R : radical (a*b*c)=radical a*radical b*radical c := by
    rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (ac.mul_left bc)),radical_mul (Nat.coprime_iff_isRelPrime.mp cp)]
  rw [R]
  let t := pairRad a b c
  have A : t ≤ radical a*radical b := min_le_left _ _
  have B : t ≤ radical a*radical c := (min_le_right _ _).trans (min_le_left _ _)
  have C : t ≤ radical b*radical c := (min_le_right _ _).trans (min_le_right _ _)
  calc
    _ = t*t*t := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul A B) C
    _ = _ := by ring

private theorem absorb_cost {ε δ t K c R : ℝ}
    (hK : 0 < K) (hc : 0 < c) (hR : 0 < R) (ht : 0 < t)
    (he : (1+δ)*t = 1+ε) (hs : (1-3*δ)*t = 1)
    (h : c^4 ≤ K * (8*R*c^3)^(1+δ)) :
    c ≤ Real.exp (t*(Real.log K+(1+δ)*Real.log 8))*R^(1+ε) := by
  have hlog := Real.log_le_log (pow_pos hc 4) h
  rw [Real.log_pow, Real.log_mul hK.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (pow_ne_zero _ hc.ne'),
    Real.log_mul (by norm_num) hR.ne', Real.log_pow] at hlog
  norm_num1 at hlog
  have hlin : (1-3*δ)*Real.log c ≤ Real.log K + (1+δ)*Real.log 8 + (1+δ)*Real.log R := by
    linarith only [hlog]
  have hm := mul_le_mul_of_nonneg_right hlin ht.le
  have hcost : Real.log c ≤ t*(Real.log K+(1+δ)*Real.log 8) + (1+ε)*Real.log R := by
    calc
      Real.log c = ((1-3*δ)*Real.log c)*t := by rw [mul_right_comm, hs, one_mul]
      _ ≤ _ := hm
      _ = _ := by rw [add_mul, mul_right_comm (1+δ), he]; ring
  rw [← Real.log_le_log_iff hc (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR _)),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hR _).ne', Real.log_exp, Real.log_rpow hR]
  exact hcost

/-- For each source accuracy, test just one permissible Euclidean branch
at source points surviving a two-support threshold. -/
def SparseTransfer : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ a b c : ℕ, 0<a → 0<b → a.Coprime b → a+b=c →
    ((pairRad a b c:ℕ):ℝ)^(3*(1+ε)) ≤ (c:ℝ)^2 →
    ∃ u v : ℕ, ((u=a ∧ v=b) ∨ (u=b ∧ v=a)) ∧ v%2=1 ∧
      (((c^2+u^2:ℕ):ℝ)^2 ≤ C *
        ((radical ((v*(c+u))*(2*c*u)*(c^2+u^2)):ℕ):ℝ)^(1+ε/(4+3*ε)))

private theorem branch_cost {u v c : ℕ} (hu : 0<u) (hv : 0<v) (eq : u+v=c) :
    radical ((v*(c+u))*(2*c*u)*(c^2+u^2)) ≤ 8*radical (u*v*c)*c^3 := by
  let e := 2*(c+u)*(c^2+u^2)
  have hc : 0<c := by omega
  have E : 0<e := by dsimp [e]; positivity
  have split : (v*(c+u))*(2*c*u)*(c^2+u^2)=(u*v*c)*e := by dsimp [e]; ring
  have basic := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos (u*v*c)) (Nat.radical_pos e))
    (radical_mul_dvd (a:=u*v*c) (b:=e))
  have uc : u≤c := by omega
  have ele : e≤8*c^3 := by
    calc
      e ≤ 2*(c+c)*(c^2+c^2) := by dsimp [e]; gcongr
      _ = _ := by ring
  rw [split]
  calc
    _ ≤ _ := basic
    _ ≤ _ := Nat.mul_le_mul_left (radical (u*v*c)) ((Nat.radical_le_self_iff.mpr E.ne').trans ele)
    _ = _ := by ring

theorem classicalABC_of_sparseTransfer (h : SparseTransfer) : ClassicalABC := by
  intro ε he
  let δ := ε/(4+3*ε)
  let t := (4+3*ε)/4
  have den : 0<4+3*ε := by linarith
  have dt : 0<δ := div_pos he den
  have tt : 0<t := by dsimp [t]; positivity
  have p1 : (1+δ)*t=1+ε := by dsimp [δ,t]; field_simp; ring
  have p2 : (1-3*δ)*t=1 := by dsimp [δ,t]; field_simp; ring
  obtain ⟨C,H⟩ := h ε he
  let K := max 1 C
  have kp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T := Real.exp (t*(Real.log K+(1+δ)*Real.log 8))
  refine ⟨max 1 T,fun a b c ha hb cp eq => ?_⟩
  let R : ℝ := ((radical (a*b*c):ℕ):ℝ)
  have rp : 0<R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have cm : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  by_cases easy : (c:ℝ) ≤ R^(1+ε)
  · exact easy.trans (le_mul_of_one_le_left (Real.rpow_nonneg rp.le _) (le_max_left _ _))
  have pnon : (0:ℝ) ≤ (pairRad a b c:ℕ) := by positivity
  have cube : ((pairRad a b c:ℕ):ℝ)^3 ≤ R^2 := by dsimp [R]; exact_mod_cast pair_cube_le cp eq
  have sparse : ((pairRad a b c:ℕ):ℝ)^(3*(1+ε)) ≤ (c:ℝ)^2 := by
    calc
      _ = (((pairRad a b c:ℕ):ℝ)^3)^(1+ε) := by rw [Real.rpow_mul pnon]; norm_num
      _ ≤ (R^2)^(1+ε) := Real.rpow_le_rpow (by positivity) cube (by linarith)
      _ = (R^(1+ε))^2 := by rw [←Real.rpow_natCast_mul rp.le,←Real.rpow_mul_natCast rp.le]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg rp.le _) (le_of_not_ge easy) _
  obtain ⟨u,v,choice,_,bound⟩ := H a b c ha hb cp eq sparse
  have uv : u+v=c := by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hu : 0<u := by rcases choice with hh|hh <;> omega
  have hv : 0<v := by rcases choice with hh|hh <;> omega
  have re : radical (u*v*c)=radical (a*b*c) := by
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mul_comm]
  have rc := branch_cost hu hv uv
  rw [re] at rc
  let S : ℝ := ((radical ((v*(c+u))*(2*c*u)*(c^2+u^2)):ℕ):ℝ)
  have spos : 0<S := by dsimp [S]; exact_mod_cast Nat.radical_pos _
  have large : (c:ℝ)^4 ≤ ((c^2+u^2:ℕ):ℝ)^2 := by push_cast; nlinarith [sq_nonneg ((c:ℝ)*(u:ℝ))]
  have main := absorb_cost kp cm rp tt p1 p2 (calc
    (c:ℝ)^4 ≤ _ := large
    _ ≤ C*S^(1+δ) := bound
    _ ≤ K*S^(1+δ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg spos.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow spos.le
      (by dsimp only [R,S]; exact_mod_cast rc) (by linarith)) kp.le)
  exact main.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg rp.le _))

#print axioms common_aux_dvd_fifteen
#print axioms classicalABC_of_sparseTransfer
end ABCFanout.TransferPairs
