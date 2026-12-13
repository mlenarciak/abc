import BrightData16
import BrightLogBounds

/-!
# An explicit quartic perturbation of the logistic law

The coordinate is t ∈ [0,1] and u = (1-2t)^2. The density and quantile
speed factors have nonnegative coefficients in u.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

namespace Quartic

def u (t : ℝ) := (1 - 2*t)^2
def D (t : ℝ) := (7337145 + 1544730*u t + 739725*(u t)^2) / 8000000
def W (t : ℝ) := (7639340 + 872400*u t + 349300*(u t)^2) / 8000000
def aux (t : ℝ) := (132571 + 29589*u t) / 800000
def C (t : ℝ) := (1 - 2*t)*aux t

lemma ub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ u t ∧ u t ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold u
  nlinarith [ht.1, ht.2]

lemma ax {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ aux t ∧ aux t ≤ 1/2 := by
  unfold aux
  exact ⟨by linarith [(ub ht).1], by linarith [(ub ht).2]⟩

lemma cum (t : ℝ) : data.P.val t = t + t * (1-t) * C t := by
  norm_num [data, PC.val, Coefs.eval, C, aux, u]
  ring

lemma density (t : ℝ) : data.D.val t = D t := by
  norm_num [data, PC.val, Coefs.eval, D, u]
  ring

lemma dcum (t : ℝ) : data.P.diff.val t = D t := by
  norm_num [data, PC.diff, PC.val, Coefs.diff, Coefs.add, Coefs.eval, D, u]
  ring

lemma scale (t : ℝ) : data.V.val t = t * (1-t) * W t := by
  norm_num [data, PC.val, Coefs.eval, W, u]
  ring

def law : Model where
  D := D
  W := W
  C := C
  dcont := by unfold D u; fun_prop
  wcont := by unfold W u; fun_prop
  ccont := by unfold C aux u; fun_prop
  dpos t ht := by
    unfold D
    linarith [(ub ht).1, sq_nonneg (u t)]
  wpos t ht := by
    unfold W
    have hu := ub ht
    constructor
    · linarith [hu.1, sq_nonneg (u t)]
    nlinarith [hu.1, hu.2]
  csmall t ht := by
    rw [C, abs_mul, abs_of_nonneg (ax ht).1]
    have hu : |1 - 2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (mul_le_of_le_one_left (ax ht).1 hu).trans (ax ht).2
  hD t := by
    rw [← funext cum, ← dcum]
    exact data.P.deriv t

lemma fits : data.Fits law := ⟨funext density, funext scale, funext cum⟩

theorem valid : data.tests.Valid law :=
  fits.valid pos_metric pos_mass centered orthogonal

theorem lower_bound (i : Fin 16) : (lower i).val ≤ data.tests.weight law i :=
  fits.weight_le valid lower lower_cert i

lemma B_ge {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ law.B t := by
  have he : law.B t = 1 + u t * aux t * (1 - t * (1-t) * aux t) := by
    change (1 + (1 - t) * C t) * (1 - t * C t) = _
    rw [C, u]
    ring
  have ht' : t * (1-t) ≤ 1 := by nlinarith [sq_nonneg (1 - 2*t)]
  have h : t * (1-t) * aux t ≤ 1 :=
    (mul_le_of_le_one_left (ax ht).1 ht').trans (by linarith [(ax ht).2])
  rw [he]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (ub ht).1 (ax ht).1) (sub_nonneg.mpr h))

def Wc : PC := ⟨[110763, -78550, 148410, -139720, 69860], 100000, by decide +kernel⟩

def Bc : PC :=
  ⟨[48108000000, -39993291600, 72637534120, -75760298441, 67561718407,
    -45423582939, 31484027505, -14008142736, 3502035684],
    40000000000, by decide +kernel⟩

lemma Wc_val (t : ℝ) : Wc.val t = law.W t := by
  change _ = W t
  norm_num [Wc, PC.val, Coefs.eval, W, u]
  ring

lemma Bc_val (t : ℝ) : Bc.val t = law.B t := by
  change _ = (1 + (1 - t) * C t) * (1 - t * C t)
  norm_num [Bc, PC.val, Coefs.eval, C, aux, u]
  ring

def negLog (p : PC) (k : ℕ) := ((PC.frac Fr.one).sub p).series k 0

def entropyCode : PC :=
  data.D.mul (((negLog Wc 9).add (negLog data.D 9)).sub (negLog Bc 8))

def costCode : PC :=
  Bc.mul (((PC.frac Fr.one).sub Wc).boundInv 8)

lemma negLog_val (p : PC) (k : ℕ) (t : ℝ) :
    (negLog p k).val t = Series.horner k 0 (1 - p.val t) := by
  rw [negLog, PC.val_series, PC.val_sub, PC.val_frac, Fr.val_one]

lemma entropy_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    entropyCode.val t ≤ law.D t * law.corr t := by
  rw [entropyCode, PC.val_mul, PC.val_sub, PC.val_add, negLog_val, negLog_val, negLog_val,
    Wc_val, Bc_val, fits.density, Model.corr]
  have hw := Series.lower_odd (n := 9) ⟨4, rfl⟩
    (show 1 - law.W t < 1 by linarith [(law.wpos t ht).1])
  have hd := Series.lower_odd (n := 9) ⟨4, rfl⟩
    (show 1 - law.D t < 1 by linarith [law.dpos t ht])
  have hb := Series.upper_even (n := 8) ⟨4, rfl⟩ (sub_nonpos.mpr (B_ge ht))
  rw [sub_sub_cancel] at hw hd hb
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [law.dpos t ht])

lemma cost_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    law.B t ≤ law.W t * costCode.val t := by
  have hh := PC.val_boundInv ((PC.frac Fr.one).sub Wc) 8 t
  rw [PC.val_sub, PC.val_frac, Fr.val_one, Wc_val, sub_sub_cancel] at hh
  have hp : 0 ≤ (1 - law.W t) ^ 8 * (1 - 2 * (1 - law.W t)) :=
    mul_nonneg (by positivity) (by linarith [(law.wpos t ht).1])
  rw [costCode, PC.val_mul, Bc_val, mul_left_comm, hh]
  exact le_mul_of_one_le_right (law.B_bounds ht).1.le (le_add_of_nonneg_right hp)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

lemma entropy_integral :
    0.056812361 ≤ (∫ t in (0 : ℝ)..1, entropyCode.val t) := by
  have hh : Fr.le ⟨56812361,1000000000,by decide +kernel⟩ entropyCode.avg := by
    decide +kernel
  rw [PC.integral]
  refine le_trans ?_ (Fr.val_le hh)
  norm_num [Fr.val]

lemma cost_integral :
    (∫ t in (0 : ℝ)..1, costCode.val t) ≤ 1.061022567 := by
  have hh : Fr.le costCode.avg ⟨1061022567,1000000000,by decide +kernel⟩ := by
    decide +kernel
  rw [PC.integral]
  refine le_trans (Fr.val_le hh) ?_
  norm_num [Fr.val]

end Quartic

end BrightABC.Quantile
