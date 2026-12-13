module

public import SeparateLaplace
import all OAI.NumberTheory.ABC.Count.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

public lemma order_bounds {s k : ℕ} (hm : 10^16 ≤ s) (hk₁ : (k:ℝ)-1 ≤ log s)
    (hk₂ : log s ≤ k) :
    32 ≤ log s ∧ 4096*(k:ℝ)^2 ≤ s ∧ log (4*k) ≤ log s/4 := by
  have hm' : (10:ℝ)^16 ≤ s := by exact_mod_cast hm
  have hs : 0 < (s:ℝ) := by linarith
  have hL : 32 ≤ log s := by
    rw [le_log_iff_exp_le hs,show (32:ℝ)=↑(32:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 3 by linarith only [exp_one_lt_d9]) 32).trans
      (by linarith only [hm'])
  have hk : 0 < (k:ℝ) := by linarith
  refine ⟨hL,?_,?_⟩
  · have hh := pow_div_factorial_le_exp _ (show 0 ≤ log s by linarith) 8
    rw [exp_log hs,show Nat.factorial 8 = 40320 by decide] at hh
    push_cast at hh
    have hh₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 32 by norm_num) hL 6
    have hh₂ := pow_le_pow_left₀ hk.le (show (k:ℝ) ≤ 2*log s by linarith) 2
    linarith only [hh,hh₂,sq_nonneg (log s),mul_le_mul_of_nonneg_right hh₁ (sq_nonneg (log s))]
  · rw [show 4*(k:ℝ)=2^7*(k/32) by ring,log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)/32),hk₁,hL]

@[expose] public def put (α D x : ℝ) := max (α*D+1-x) 0

variable {s p D k : ℕ} {R E m t α θ : ℝ}

public structure Params (s p D k : ℕ) (R E m t α θ : ℝ) : Prop where
  hm : 10^16 ≤ m
  heq : (s:ℝ) = m
  hk : 36 ≤ (k:ℝ)
  hklog : log m ≤ k
  hklow : (k:ℝ)-1 ≤ log m
  hks : 16384*(k:ℝ) ≤ m
  hs : 2 ≤ s
  scale : R * (6*log m) = D
  hR : 0 < R
  hR1 : 4*(k:ℝ) ≤ R
  hsmall : (k:ℝ)*R ≤ 6*D/35
  hRD : R ≤ D/210
  hE : 100 ≤ E
  hEm : E*m = D
  hmesh : ((s:ℝ)+k)*(p:ℝ)^(s-1)/R ≤ 1/(8*s)
  hstrike : 60*t ≤ 1
  hweight : 4*E ≤ t*D
  ht : t*(k:ℝ) = log k / 6
  hα : α*D = D/6-R*log (4*k)
  hA : D/8 ≤ α*D
  hθ : 1/2 ≤ θ
  hθ' : θ < 1
  hθeq : θ = 1 - 2/(k:ℝ)
  hlo : ∀ i : Slot s, 0 < i.2.val → 3 ≤ energy' p θ i

public lemma min_log {x : ℝ} (h : 10^16 ≤ x) : 36 ≤ log x := by
  have h0 : 0 < x := by linarith only [h]
  rw [le_log_iff_exp_le h0,show (36:ℝ) = ↑(36:ℕ)*1 by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 36).trans ((by norm_num : (2.7182818286:ℝ)^36 ≤ 10^16).trans h)

public lemma log_limit {x : ℝ} (h : 36 ≤ x) : 10 * log x ≤ x := by
  have h0 : 0 < x := by linarith only [h]
  have hu := log_le_sub_one_of_pos (show 0 < x/36 by positivity)
  rw [log_div h0.ne' (by norm_num),show (36:ℝ)=2^2*3^2 by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow,log_pow] at hu
  push_cast at hu
  linarith only [hu,log_two_lt_d9,log_three_lt_d9,h]

public theorem params (hkp : 2*k ≤ p) (hM : 10^16 ≤ s)
    (hk₁ : (k:ℝ)-1 ≤ log s) (hk₂ : log s ≤ k)
    (ha : α = 1/6-log (4*k)/(6*log s)) (ht : t = log k/(6*(k:ℝ)))
    (hD : s^3 * p^(s-1) ≤ D) :
    ∃ R, Params s p D k R (1/(s:ℝ)*D) s t α (1-2/(k:ℝ)) := by
  obtain ⟨hMlog,hks,ha'⟩ := order_bounds hM hk₁ hk₂
  have hm : 10^16 ≤ (s:ℝ) := by exact_mod_cast hM
  have hk : 36 ≤ (k:ℝ) := (min_log hm).trans hk₂
  have hp : k ≤ p := by omega
  have hlog := min_log hm
  have hk0 : 0 < (k:ℝ) := by linarith
  have hsk : 16384*(k:ℝ) ≤ s := by
    linarith only [hk,hks,mul_le_mul_of_nonneg_left hk hk0.le]
  have hs : 2 ≤ s := by omega
  have hs' : 0 < (s:ℝ) := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (Nat.cast_pos.mp hk0) hp
  have hp' : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp0
  have hD' : (s:ℝ)^3 * (p:ℝ)^(s-1) ≤ D := by exact_mod_cast hD
  have hDs : (s:ℝ)^3 ≤ D :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp')).trans hD'
  have hD0 : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hDs
  have hHpos : 0 < 6 * log s := by linarith only [hMlog]
  let R := (D:ℝ) / (6*log s)
  have hR : 0 < R := div_pos hD0 hHpos
  have hRH : R * (6*log s) = (D:ℝ) := div_mul_cancel₀ _ hHpos.ne'
  have hb : (s:ℝ)*s ≤ D := by
    have h₁ := mul_nonneg (sq_nonneg (s:ℝ)) (show 0 ≤ (s:ℝ)-1 by linarith)
    exact le_trans (by linarith only [h₁]) hDs
  have hE : 100 ≤ (1/(s:ℝ))*D := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hs']
    linarith only [hb,mul_le_mul_of_nonneg_left hm hs'.le,hs']
  have hα : α*D = D/6-R*log (4*k) := by
    rw [ha]
    unfold R
    ring
  refine ⟨R,hm,rfl,hk,hk₂,hk₁,hsk,hs,hRH,hR,?_,?_,?_,hE,?_,?_,?_,?_,?_,hα,?_,?_,?_,rfl,?_⟩
  · apply le_of_mul_le_mul_right _ hHpos
    rw [hRH]
    exact le_trans (mul_le_mul (by linarith) (by linarith) hHpos.le hs'.le) hb
  · linarith only [hRH,mul_le_mul_of_nonneg_left hk₁ hR.le,mul_le_mul_of_nonneg_left hlog hR.le]
  · linarith only [hRH,mul_le_mul_of_nonneg_left hlog hR.le,hR]
  · field_simp
  · rw [div_le_div_iff₀ hR (by positivity : 0 < 8*(s:ℝ))]
    apply le_of_mul_le_mul_right _ hHpos
    have hz : ((s:ℝ)+k)*(6*log s) ≤ (2*s)*(s/16) := by
      exact mul_le_mul (by linarith) (by linarith only [hsk,hk₂]) hHpos.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hz
      (show 0 ≤ (p:ℝ)^(s-1)*s*8 by positivity),hD',hRH]
  · rw [ht]
    field_simp
    linarith only [log_limit hk]
  · have hlg : 1 ≤ log k := by
      rw [le_log_iff_exp_le hk0]
      linarith only [exp_one_lt_d9,hk]
    rw [ht]
    field_simp
    linarith only [hsk,mul_le_mul_of_nonneg_right hlg hs'.le]
  · rw [ht]
    field_simp
  · linarith only [hα,hRH,mul_le_mul_of_nonneg_left ha' hR.le]

  · have hh : 2/(k:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith
    linarith only [hh]
  · linarith only [show 0 < 2/(k:ℝ) by positivity]
  · intro i hi
    have hz : 2*(k:ℝ) ≤ (p:ℝ)^i.2.val := (show 2*(k:ℝ) ≤ p by exact_mod_cast hkp).trans
      (le_self_pow₀ hp' hi.ne')
    have hr : 2/(k:ℝ) ≤ rate (1-2/(k:ℝ)) i.2.val := by
      rw [rate,ite_eq_right hi.ne']
      exact le_trans (by linarith) (le_max_left ..)
    unfold energy' wt
    refine le_trans ?_ (mul_le_mul hr hz (by positivity) ((by positivity : 0 ≤ 2/(k:ℝ)).trans hr))
    field_simp
    norm_num

namespace Params

public lemma mpos (h : Params s p D k R E m t α θ) : 0 < m := by linarith only [h.hm]
public lemma Epos (h : Params s p D k R E m t α θ) : 0 < E := by linarith only [h.hE]
public lemma kpos (h : Params s p D k R E m t α θ) : 0 < k :=
  Nat.one_le_cast.mp (show 1 ≤ (k:ℝ) by linarith only [h.hk])
public lemma ratio (h : Params s p D k R E m t α θ) : 1000 * E ≤ D := by
  linarith only [h.hEm,mul_le_mul_of_nonneg_left h.hm h.Epos.le,h.Epos]
public lemma RD (h : Params s p D k R E m t α θ) : R ≤ D/8 := by
  linarith only [h.hRD,h.hR]
public lemma low (h : Params s p D k R E m t α θ) :
    R/k * exp (k*(α*D+1)/R-1) * ((Nat.factorial k:ℝ) * exp (1/4)) ≤
      (s:ℝ)^k * (E/64) := by
  have hm := h.mpos
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  have hR := h.hR
  have he := h.Epos
  have hx : k*(α*D+1)/R-1+1/4 ≤ k*(log m-log (4*k)) := by
    rw [← le_sub_iff_add_le, sub_le_iff_le_add,div_le_iff₀ h.hR]
    have hh := congrArg (fun y : ℝ => (k:ℝ)*y) h.scale
    have hh' := congrArg (fun y : ℝ => (k:ℝ)*y) h.hα
    linarith only [h.hR1,hh,hh']
  have hpow : m ≤ (4:ℝ)^k := by
    rw [← exp_log (by positivity : 0 < m)]
    refine (exp_le_exp.mpr h.hklog).trans ?_
    rw [← mul_one (k:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 4 by linarith only [exp_one_lt_d9]) k
  have hfac : (Nat.factorial k:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hupper : R/k * (m/(4*k))^k * (k:ℝ)^k * 4^k ≤ (s:ℝ)^k * R := by
    calc
      _ = R/k * (m)^k := by
        rw [mul_assoc, mul_assoc (R/k), ← mul_pow, ← mul_pow]
        congr 2
        field_simp
      _ ≤ R*(s:ℝ)^k := mul_le_mul
        (div_le_self hR.le (by linarith only [h.hk])) (pow_le_pow_left₀ (by positivity) h.heq.ge k)
          (by positivity) hR.le
      _ = _ := mul_comm ..
  calc
    _ = R/k * exp (k*(α*D+1)/R-1+1/4) * (Nat.factorial k:ℝ) := by rw [exp_add];ring
    _ ≤ R/k * exp (k*(log m-log (4*k))) * (k:ℝ)^k :=
      mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by positivity))
        hfac (by positivity) (by positivity)
    _ ≤ _ := by
      rw [exp_nat_mul,exp_sub,exp_log hm,exp_log (by positivity : 0 < 4*(k:ℝ))]
      apply le_of_mul_le_mul_right _ (show 0 < (4:ℝ)^k by positivity)
      refine hupper.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [h.hRD,h.hEm,he, mul_le_mul_of_nonneg_left hpow he.le,hR]) (by positivity)
end Params

public theorem put_bound (hp : 0 < p) (h : Params s p D k R E m t α θ) :
    ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * put α D (weight (xWt p) x) ≤
      ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * (E/64) := by
  have hh := laplace h.kpos hp h.hs (by linarith only [h.hθ]) h.hθ' (fun i hi => (by norm_num : (1:ℝ) ≤ 3).trans (h.hlo i hi)) h.hR h.RD h.hmesh
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.hs)
  have hR := h.hR
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  apply le_of_mul_le_mul_left _ (pow_pos hs k)
  have ht := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ R/k*exp (k*(α*D+1)/R-1))
  refine le_trans ?_ (ht.trans ?_)
  · simp only [mul_sum]
    refine sum_le_sum fun x _ => ?_
    let v := weight (xWt p) x
    have hz : put α D v ≤ R/k * exp (k*(α*D+1)/R-1) * exp (-(k*v/R)) := by
      rw [mul_assoc,← exp_add, show k*(α*D+1)/R-1+-(k*v/R) = k*(α*D+1-v)/R-1 by ring]
      have h₀ := mul_le_mul_of_nonneg_left
        (add_one_le_exp (k*(α*D+1-v)/R-1)) hR.le
      rw [sub_add_cancel,mul_div_cancel₀ _ hR.ne'] at h₀
      exact max_le (by rw [div_mul_eq_mul_div, le_div_iff₀ hk]; linarith only [h₀]) (by positivity)
    have hμ : 0 < mass (energy' p θ) R x := exp_pos _
    unfold v at hz
    linear_combination ((s:ℝ)^k*mass (energy' p θ) R x) * hz
  · rw [← mul_assoc,← sum_mul,mul_left_comm ((s:ℝ)^k),mul_comm _ ((s:ℝ)^k*(E/64))]
    exact mul_le_mul_of_nonneg_right h.low (sum_nonneg fun _ _ => (exp_pos _).le)

end ABCHeight.Quad
