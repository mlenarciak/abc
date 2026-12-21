import Triangle
import Iut.Abc.Classical

namespace Triangle
open UniqueFactorizationMonoid

def Criterion : Prop := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, 0<K ∧ ∀ u v : ℕ,
  0<u → 0<v → u.Coprime v → IsSquare (Q u v) →
  ((u+v:ℕ):ℝ)^2 ≤ K*((radical (u*v*(u+v)):ℕ):ℝ)^(1+ε)

theorem to_abc (test : Criterion) : Iut.ClassicalABC := by
  intro ε he
  let δ := ε/(4+3*ε)
  have hd : 0<δ := by dsimp [δ];positivity
  have heq : (1+ε)*(1-3*δ)=1+δ := by dsimp [δ];field_simp;ring
  obtain ⟨K,hK,htest⟩ := test δ hd
  let M := 36*K*(4:ℝ)^(1+δ)
  have hM : 0<M := by dsimp [M];positivity
  let D := M^((1+ε)/(1+δ))
  have ordered {u v : ℕ} (h : v<u) (hv : 0<v) (hc : u.Coprime v) :
      ((u+v:ℕ):ℝ) ≤ D*((radical (u*v*(u+v)):ℕ):ℝ)^(1+ε) := by
    obtain ⟨a,b,z,ha,hb,hab,hz,hlo,hr⟩ := normalized h hv hc
    let c : ℕ := u+v
    let R := radical (u*v*(u+v))
    have hc' : 0<(c:ℝ) := by dsimp [c];positivity
    have hR : 0<(R:ℝ) := by exact_mod_cast Nat.radical_pos _
    have ht := htest a b ha hb hab ⟨z,by simpa only [pow_two] using hz⟩
    have h0 : (c:ℝ)^4 ≤ 36*((a+b:ℕ):ℝ)^2 := by
      exact_mod_cast (show c^4 ≤ 36*(a+b)^2 by
        calc c^4 = (c^2)^2 := by ring
             _ ≤ (6*(a+b))^2 := Nat.pow_le_pow_left hlo _
             _ = _ := by ring)
    have hh : (c:ℝ)^4 ≤ M*((c:ℝ)^3*(R:ℝ))^(1+δ) := calc
      _ ≤ 36*(K*((radical (a*b*(a+b)):ℕ):ℝ)^(1+δ)) := h0.trans (by gcongr)
      _ ≤ 36*(K*(4*((c:ℝ)^3*(R:ℝ)))^(1+δ)) := by
        gcongr
        exact_mod_cast (hr.trans_eq (by dsimp [R,c];ring))
      _ = _ := by dsimp [M];rw [Real.mul_rpow (by norm_num) (by positivity)];ring
    have hl := Real.log_le_log (pow_pos hc' 4) hh
    rw [Real.log_pow,Real.log_mul hM.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity),Real.log_mul (pow_pos hc' 3).ne' hR.ne',Real.log_pow] at hl
    change (c:ℝ) ≤ M^((1+ε)/(1+δ))*(R:ℝ)^(1+ε)
    rw [← Real.log_le_log_iff hc' (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hR _)),
      Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hR _).ne',
      Real.log_rpow hM, Real.log_rpow hR]
    have hscale : 0<(1+ε)/(1+δ) := by positivity
    have hn : (1+ε)/(1+δ)*(1-3*δ)=1 := by field_simp;linarith only [heq]
    have h2 := mul_le_mul_of_nonneg_left hl hscale.le
    have h3 : (1+ε)/(1+δ)*(1+δ)=1+ε := by field_simp
    linear_combination h2 - congrArg (fun w : ℝ => w*Real.log c) hn +
      congrArg (fun w : ℝ => w*Real.log R) h3
  refine ⟨max 2 D, fun a b c ha hb hab hsum => ?_⟩
  subst c
  have hr1 : (1:ℝ) ≤ (radical (a*b*(a+b)):ℕ) := by exact_mod_cast Nat.radical_pos _
  have hrp := Real.one_le_rpow hr1 (by positivity : 0 ≤ 1+ε)
  rcases lt_trichotomy a b with h|h|h
  · have hh := ordered h ha hab.symm
    rw [Nat.add_comm b a, Nat.mul_comm b a] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · subst b
    have h1 : a=1 := by simpa using hab
    have hh : ((a+a:ℕ):ℝ) ≤ 2 := by subst a;norm_num
    have hm : 0 ≤ max (2:ℝ) D := le_trans (by norm_num : (0:ℝ)≤2) (le_max_left ..)
    exact hh.trans ((le_max_left 2 D).trans (le_mul_of_one_le_right hm hrp))
  · exact (ordered h hb hab).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end Triangle
#print axioms Triangle.to_abc
