import BrightPolynomial

/-!
# One-sided bounds on real logarithms

We use the polynomial ∑ (i = 1 to n) x^i / i evaluated by Horner's
method. Its residual has derivative x^n/(1 - x).
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

namespace Series

def horner : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, k, t => t * (1 / (k + 1 : ℝ) + horner n (k+1) t)

lemma residual (n k : ℕ) (t : ℝ) :
    ∃ a : ℝ, HasDerivAt (fun x => x ^ k * horner n k x) a t ∧
      (1 - t) * a = t ^ k * (1 - t ^ n) := by
  induction n generalizing k with
  | zero =>
    exact ⟨0, by simp only [horner, mul_zero]; exact hasDerivAt_const _ _, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, he⟩ := ih (k+1)
    have hpow : HasDerivAt (fun x : ℝ => x ^ (k+1) * (1 / (k + 1 : ℝ))) (t ^ k) t := by
      convert ((hasDerivAt_id' t).pow (k+1)).mul_const (1 / (k + 1 : ℝ)) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
      field_simp
    have e : (fun x : ℝ => x ^ k * horner (n+1) k x) =
        (fun x : ℝ => x ^ (k+1) * (1 / (k + 1 : ℝ)) +
          x ^ (k+1) * horner n (k+1) x) := by
      funext x
      rw [horner, pow_succ]
      ring
    rw [e]
    refine ⟨_, hpow.fun_add ha, ?_⟩
    rw [mul_add, he, pow_succ, pow_succ]
    ring

def error (n : ℕ) (t : ℝ) := -log (1-t) - horner n 0 t

lemma zero (n : ℕ) : error n 0 = 0 := by
  cases n <;> simp [error, horner]

lemma deriv (n : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (error n) (t ^ n / (1-t)) t := by
  obtain ⟨a, ha, he⟩ := residual n 0 t
  simp only [pow_zero, one_mul] at ha he
  have hh := ((((hasDerivAt_id' t).const_sub 1).log
    (sub_pos.mpr ht).ne').neg).fun_sub ha
  have e : -(-1 / (1-t)) - a = t ^ n / (1-t) := by
    field_simp [(sub_pos.mpr ht).ne']
    linarith
  rw [← e]
  exact hh

lemma error_cont (n : ℕ) : ContinuousOn (error n) (Iio (1 : ℝ)) :=
  fun _ h => (deriv n h).continuousAt.continuousWithinAt

lemma lower_nonneg {n : ℕ} {t : ℝ} (ht : t < 1) (hz : 0 ≤ t) :
    horner n 0 t ≤ -log (1-t) := by
  have hh : MonotoneOn (error n) (Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => u ^ n / (1-u)) (convex_Ico _ _)
      ((error_cont n).mono (fun _ h => h.2))
      (fun _ h => (deriv n (interior_subset h).2).hasDerivWithinAt) ?_
    intro x h
    exact div_nonneg (pow_nonneg (interior_subset h).1 _) (sub_pos.mpr (interior_subset h).2).le
  have h := hh (show 0 ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, one_pos⟩) ⟨hz, ht⟩ hz
  rw [zero, error] at h
  exact sub_nonneg.mp h

lemma lower_odd {n : ℕ} (hn : Odd n) {t : ℝ} (ht : t < 1) :
    horner n 0 t ≤ -log (1-t) := by
  rcases le_total 0 t with hp | hm
  · exact lower_nonneg ht hp
  have h0 : Iic (0 : ℝ) ⊆ Iio 1 := fun _ h => mem_Iio.mpr ((mem_Iic.mp h).trans_lt one_pos)
  have hh : AntitoneOn (error n) (Iic (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u => u ^ n / (1-u)) (convex_Iic _) ((error_cont n).mono h0)
      (fun _ h => (deriv n (mem_Iio.mp (h0 (interior_subset h)))).hasDerivWithinAt) ?_
    intro x h
    exact div_nonpos_of_nonpos_of_nonneg (hn.pow_nonpos (mem_Iic.mp (interior_subset h)))
      (sub_pos.mpr (mem_Iio.mp (h0 (interior_subset h)))).le
  have h := hh (mem_Iic.mpr hm) (mem_Iic.mpr le_rfl) hm
  rw [zero, error] at h
  exact sub_nonneg.mp h

lemma upper_even {n : ℕ} (hn : Even n) {t : ℝ} (ht : t ≤ 0) :
    -log (1-t) ≤ horner n 0 t := by
  have hh : MonotoneOn (error n) (Iio (1 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => u ^ n / (1-u)) (convex_Iio _) (error_cont n)
      (fun _ h => (deriv n (mem_Iio.mp (interior_subset h))).hasDerivWithinAt) ?_
    intro x h
    exact div_nonneg (hn.pow_nonneg x) (sub_pos.mpr (mem_Iio.mp (interior_subset h))).le
  have h := hh (mem_Iio.mpr (ht.trans_lt one_pos)) (mem_Iio.mpr one_pos) ht
  rw [zero, error] at h
  exact sub_nonpos.mp h

end Series

def Fr.series (x : Fr) : ℕ → ℕ → Fr
  | 0, _ => Fr.zero
  | n+1, k => x.mul (Fr.add ⟨1,k+1,Nat.succ_pos k⟩ (x.series n (k+1)))

lemma Fr.val_series (x : Fr) (n k : ℕ) :
    (x.series n k).val = Series.horner n k x.val := by
  induction n generalizing k with
  | zero => rw [series, val_zero, Series.horner]
  | succ n ih =>
    rw [series, val_mul, val_add, ih, Series.horner]
    simp [val]

def PC.series (p : PC) : ℕ → ℕ → PC
  | 0, _ => PC.frac Fr.zero
  | n+1, k => p.mul ((PC.frac ⟨1,k+1,Nat.succ_pos k⟩).add (p.series n (k+1)))

lemma PC.val_series (p : PC) (n k : ℕ) (t : ℝ) :
    (p.series n k).val t = Series.horner n k (p.val t) := by
  induction n generalizing k with
  | zero => rw [series, val_frac, Fr.val_zero, Series.horner]
  | succ n ih =>
    rw [series, val_mul, val_add, val_frac, ih, Series.horner]
    simp [Fr.val]

def PC.boundInv (p : PC) : ℕ → PC
  | 0 => PC.frac ⟨2,1,Nat.zero_lt_one⟩
  | n+1 => (PC.frac Fr.one).add (p.mul (p.boundInv n))

lemma PC.val_boundInv (p : PC) (n : ℕ) (t : ℝ) :
    (1 - p.val t) * (p.boundInv n).val t =
      1 + p.val t ^ n * (1 - 2 * p.val t) := by
  induction n with
  | zero =>
    rw [boundInv, val_frac]
    norm_num [Fr.val]
    ring
  | succ n ih =>
    rw [boundInv, val_add, val_mul, val_frac, Fr.val_one, pow_succ]
    linear_combination p.val t * ih

end BrightABC.Quantile
