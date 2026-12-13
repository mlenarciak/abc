module

public import QuadRates
import Mathlib.Analysis.Complex.ExponentialBounds
import all OAI.NumberTheory.ABC.Count.Concentration
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

@[expose] public section

def depth (s : ℕ) := 2*s^2
def weakShift (D : ℕ) (α t θ : ℝ) (n : ℕ) :=
  θ*((n:ℝ)*(α*D-t*D)-t*D-n*D/14)
def strongShift (D : ℕ) (E : ℝ) (n : ℕ) :=
  (D:ℝ)/10 + ((n:ℝ)+1)*E/2
def weakFee (D : ℕ) (t : ℝ) (n : ℕ) := if n=0 then (51/100)*t*D else (D:ℝ)/10
def strongFee (n : ℕ) := 2/((n:ℝ)+2)

end

public lemma Params.tpos (h : Params s p D k R E m t α θ) : 0 < t := by
  by_contra! h'
  linarith only [h.ht,mul_nonpos_of_nonpos_of_nonneg h' (Nat.cast_nonneg k),
    log_pos (show (1:ℝ) < k by linarith only [h.hk])]

public lemma Params.theta (h : Params s p D k R E m t α θ) : 17/18 ≤ θ := by
  have hh : 2/(k:ℝ) ≤ 2/36 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h.hk
  linarith only [h.hθeq,hh]

public lemma Params.alpha (h : Params s p D k R E m t α θ) : D/8 ≤ α*D := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  have hh : log (4*k) ≤ log m/5 := by
    rw [show 4*(k:ℝ)=2^7*(k/32) by ring,log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [log_two_lt_d9,log_le_sub_one_of_pos
      (by positivity : 0 < (k:ℝ)/32),h.hklow,h.hk]
  linarith only [h.hα,h.scale,mul_le_mul_of_nonneg_left hh h.hR.le]

public lemma shift_tail (h : Params s p D k R E m t α θ) (n : ℕ) :
    ((n:ℝ)+1)*D/54 ≤ weakShift D α t θ (n+1) := by
  have hh : (D:ℝ)/51 ≤ α*D-2*t*D-D/14 := by
    linarith only [h.alpha,mul_le_mul_of_nonneg_right h.hstrike (Nat.cast_nonneg D),
      (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  have hb : (D:ℝ)/54 ≤ θ*(α*D-2*t*D-D/14) := by
    linarith only [mul_le_mul h.theta hh (by positivity) (by linarith only [h.hθ]),
      (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  unfold weakShift
  rw [Nat.cast_succ]
  have ht := mul_nonneg (by linarith only [h.hθ] : 0 ≤ θ)
    (mul_nonneg h.tpos.le (Nat.cast_nonneg D))
  linarith only [hb,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg n) ht]

private lemma tail_estimate (h : Params s p D k R E m t α θ) (N : ℕ) :
    ∑ n ∈ range N, exp (-(weakShift D α t θ (n+1) / R)) * weakFee D t (n+1) ≤
      (D:ℝ)/310 := by
  let q := exp (-(log m/9))
  have hq : q ≤ 1/32 := by
    unfold q
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul,one_mul]
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 32),show (32:ℝ)=2^5 by norm_num,log_pow]
    push_cast
    linarith only [log_two_lt_d9,h.hklow,h.hk]
  have hq₀ : 0 ≤ q := (exp_pos _).le
  have ht := h.tpos
  calc
    _ ≤ (D:ℝ)/320 * ∑ n ∈ range N, q^n := by
      rw [mul_sum]
      apply sum_le_sum
      intro n _
      have h₁ : exp (-(weakShift D α t θ (n+1) / R)) ≤ (1/32)*q^n := by
        refine le_trans (b := q*q^n) ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
        unfold q
        rw [← exp_nat_mul,← exp_add,exp_le_exp,← neg_div,div_le_iff₀ h.hR]
        linarith only [shift_tail h n,h.scale,congrArg (fun x : ℝ => n*x) h.scale]
      simp only [weakFee,ite_eq_right (Nat.succ_ne_zero n)]
      exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (D:ℝ)/10)).trans_eq (by ring)
    _ ≤ _ := by
      have hh : ∑ n ∈ range N, q^n ≤ 32/31 := by
        rw [geom_sum_eq (by linarith only [hq] : q ≠ 1),div_le_iff_of_neg (by linarith only [hq])]
        linarith only [pow_nonneg hq₀ N,hq]
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg D)]

private lemma square_fee (h : Params s p D k R E m t α θ) :
    exp (-(weakShift D α t θ 0 / R)) * weakFee D t 0 ≤ 17*(k:ℝ)*D/2400 := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  have hl := log_nonneg (show (1:ℝ) ≤ k by linarith only [h.hk])
  have ht := h.tpos
  have hθ : 0 < θ := by linarith only [h.hθ]
  have hx : -(weakShift D α t θ 0 / R) ≤ θ*log k := by
    simp only [weakShift,Nat.cast_zero,zero_mul,zero_div,zero_sub,sub_zero,mul_neg,
      neg_div,neg_neg]
    rw [div_le_iff₀ h.hR]
    refine le_trans (b:=θ*(6*t*k*R)) ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ hθ.le
      linarith only [congrArg (fun x : ℝ => t*x) h.scale,
        mul_le_mul_of_nonneg_left h.hklog (mul_nonneg ht.le h.hR.le)]
    · rw [mul_assoc (6:ℝ),h.ht]
      exact le_of_eq (by ring)
  have he : exp (θ*log k) * t ≤ k/72 := by
    rw [h.hθeq,sub_mul,one_mul,exp_sub,exp_log hk,div_mul_eq_mul_div,
      div_le_iff₀ (exp_pos _)]
    have hh := add_one_le_exp (2/(k:ℝ)*log k)
    have hu : 2/(k:ℝ)*log k = 12*t := by
      field_simp
      linarith only [h.ht]
    rw [hu] at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh hk.le,mul_le_mul_of_nonneg_left h.hstrike hk.le]
  simp only [weakFee,ite_true]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg D),
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (mul_nonneg ht.le (Nat.cast_nonneg D))]

public lemma weak_estimate (h : Params s p D k R E m t α θ) :
    ∑ n ∈ range (depth s), exp (-(weakShift D α t θ n / R)) * weakFee D t n ≤
      9*(k:ℝ)*D/1250 := by
  cases depth s with
  | zero => simp; positivity
  | succ N =>
    rw [sum_range_succ']
    linarith only [square_fee h,tail_estimate h N,
      mul_le_mul_of_nonneg_right h.hk (Nat.cast_nonneg D),(Nat.cast_nonneg D : (0:ℝ) ≤ D)]

private lemma stride_sum (h : Params s p D k R E m t α θ) :
    ∑ n ∈ range (depth s), strongFee n ≤ 6*(k:ℝ) := by
  have hh := harmonic_le_one_add_log (depth s)
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  have hh' : log (depth s) ≤ 1+2*log m := by
    have := h.mpos
    rw [depth,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,h.heq,log_mul
      (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  refine le_trans (b:= 2 * ∑ i ∈ Icc 1 (depth s), (i:ℝ)⁻¹) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum_of_injOn (fun i => i+1) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro i _ j _ he
      exact Nat.succ.inj he
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨by omega,mem_range.mp hj⟩
    · intro i _
      unfold strongFee
      rw [Nat.cast_succ,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · linarith only [hh,hh',h.hklog,h.hk]

public lemma strong_estimate (h : Params s p D k R E m t α θ) :
    ∑ n ∈ range (depth s), exp (-(strongShift D E n / R)) * strongFee n ≤ (k:ℝ)/32768 := by
  have hE := h.Epos
  have hP : exp (-(log m/2)) ≤ 1/1000000 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul,one_mul]
    have hh : exp (log m/2)*exp (log m/2) = m := by rw [← exp_add,add_halves,exp_log h.mpos]
    nlinarith only [hh,h.hm,exp_pos (log m/2)]
  calc
    _ ≤ 1/1000000 * ∑ n ∈ range (depth s), strongFee n := by
      rw [mul_sum]
      refine sum_le_sum fun n _ => ?_
      refine mul_le_mul_of_nonneg_right ((exp_le_exp.mpr ?_).trans hP) (by unfold strongFee;positivity)
      rw [neg_le_neg_iff,le_div_iff₀ h.hR]
      unfold strongShift
      linarith only [h.scale,mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hE.le,
        (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
    _ ≤ _ := by linarith only [stride_sum h,h.hk]

end ABCHeight.Quad
