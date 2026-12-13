import BrightSpherePolynomial

/-!
# A one-block rate with threshold 1/8

Taking m = floor(n/126) + 1 gives r² = 1/64 < (2m+1)/(n+2m).
A telescoping estimate for odd factorials yields R = (1+log 64)/126.
-/

noncomputable section
open Real MeasureTheory Filter Topology
open scoped MatrixOrder

namespace BrightABC.Sphere

def rate := (1 + log 64) / 126

def size (n : ℕ) := n / 126 + 1

lemma size_pos (n : ℕ) : 0 < (size n : ℝ) := by unfold size; positivity

lemma size_small (n : ℕ) : (n : ℝ) ≤ 126 * (size n : ℝ) := by
  exact_mod_cast (show n ≤ 126 * size n by unfold size; omega)

lemma size_large (n : ℕ) : 126 * (size n : ℝ) ≤ n + 126 := by
  exact_mod_cast (show 126 * size n ≤ n + 126 by unfold size; omega)

lemma size_threshold (n : ℕ) :
    (1 / 8 : ℝ) ^ 2 ≤ ((2 * size n : ℕ) + (1 : ℝ)) /
      (n + ((2 * size n : ℕ) : ℝ)) := by
  push_cast
  have hh := size_pos n
  rw [le_div_iff₀ (by positivity)]
  linarith [size_small n]

lemma coeff_factorial {n : ℕ} (hn : 0 < (n : ℝ)) (m : ℕ)
    (N : ℝ) (hN : n + 2 * (m : ℝ) ≤ N) :
    (2 : ℝ) ^ m * m.factorial ≤ (m + (1 : ℝ)) * N ^ m * coeff n m := by
  have hp : 0 < N := by linarith [Nat.cast_nonneg (α := ℝ) m]
  induction m with
  | zero => simp [coeff]
  | succ m ih =>
    push_cast at hN
    have hc := coeff_pos hn m
    have ht : (2 * (m : ℝ) + 1) ≤ N * ((2 * m + 1) / (n + 2 * (m : ℝ))) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have he : coeff n (m + 1) = coeff n m * ((2 * m + 1) / (n + 2 * (m : ℝ))) :=
      Finset.prod_range_succ _ _
    have hk : 2 * (m + (1 : ℝ)) * (m + 1) ≤
        (m + 2) * (N * ((2 * m + 1) / (n + 2 * (m : ℝ)))) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m : ℝ) + 2))
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [he, pow_succ, Nat.factorial_succ, pow_succ N]
    push_cast
    calc
      _ = 2 * ((m : ℝ) + 1) * (2 ^ m * (m.factorial : ℝ)) := by ring
      _ ≤ 2 * ((m : ℝ) + 1) * (((m : ℝ) + 1) * N ^ m * coeff n m) :=
        mul_le_mul_of_nonneg_left (ih (by linarith)) (by positivity)
      _ = 2 * (m + (1 : ℝ)) * (m + 1) * (N ^ m * coeff n m) := by ring
      _ ≤ (m + 2) * (N * ((2 * m + 1) / (n + 2 * (m : ℝ)))) *
          (N ^ m * coeff n m) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring

lemma coeff_uniform {n : ℕ} (hn : 0 < (n : ℝ)) :
    1 ≤ ((size n : ℝ) + 1) * exp (size n * (1 + log 64)) * coeff n (size n) := by
  let m := size n
  have hm : 0 < (m : ℝ) := size_pos n
  have h := coeff_factorial hn m (128 * m) (by linarith [show (n : ℝ) ≤ 126 * m from size_small n])
  have he : exp (m * (1 + log 64)) = exp (m : ℝ) * (64 : ℝ) ^ m := by
    rw [mul_add, mul_one, exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 64)]
  change 1 ≤ ((m : ℝ) + 1) * exp (m * (1 + log 64)) * coeff n m
  rw [he]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (2 * (m : ℝ)) ^ m)
  calc
    _ = (2 : ℝ) ^ m * (m : ℝ) ^ m := by rw [mul_one, mul_pow]
    _ ≤ 2 ^ m * (exp (m : ℝ) * m.factorial) :=
      mul_le_mul_of_nonneg_left (power_factorial m) (by positivity)
    _ = exp (m : ℝ) * (2 ^ m * m.factorial) := by ring
    _ ≤ exp (m : ℝ) * ((m + (1 : ℝ)) * (128 * m) ^ m * coeff n m) :=
      mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by rw [show 128 * (m : ℝ) = 64 * (2 * m) by ring, mul_pow 64]; ring

lemma absorb_size {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 + C / coeff n (size n) ≤ exp (n * (rate + δ)) := by
  let T := 1 + log 64
  have ht : 0 < T := by unfold T; linarith [log_pos (by norm_num : (1 : ℝ) < 64)]
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually (eventually_ge_atTop (1 + C)),
    hn.eventually (eventually_ge_atTop 3),
    hn.eventually (eventually_ge_atTop (2 * T / δ)),
    absorb_log (show 0 < δ / 2 by positivity)] with n hc h3 hT hlog
  have hn' : 0 < (n : ℝ) := by linarith
  let G := ((size n : ℝ) + 1) * exp (size n * T)
  have hg : 1 ≤ G := one_le_mul_of_one_le_of_one_le
    (by linarith [size_pos n]) (one_le_exp_iff.mpr (by positivity))
  have hg' : 1 ≤ G * coeff n (size n) := coeff_uniform hn'
  have hu : (size n : ℝ) + 1 ≤ n := by linarith [size_large n]
  have hv : (size n : ℝ) * T ≤ n * rate + T := by
    have hr : rate = T / 126 := rfl
    rw [hr]
    linarith [mul_le_mul_of_nonneg_right (size_large n) ht.le]
  have he : T ≤ n * δ / 2 := by linarith [(div_le_iff₀ hδ).mp hT]
  calc
    _ ≤ G + C * G := by
      apply add_le_add hg
      rw [div_le_iff₀ (coeff_pos hn' _), mul_assoc]
      exact le_mul_of_one_le_right hC hg'
    _ = (1 + C) * G := by ring
    _ ≤ n * ((n : ℝ) * exp (size n * T)) := by
      unfold G
      gcongr
    _ = exp (log n + log n + size n * T) := by
      rw [exp_add, exp_add, exp_log hn', mul_assoc]
    _ ≤ _ := exp_le_exp.mpr (by linarith [log_nonneg (show (1 : ℝ) ≤ n by linarith)])

variable {I : Type} [Fintype I]

def unitVec (x : I → ℝ) (i : I) := x i / √(energy x)

lemma dot_unit {x y : I → ℝ} (hx : 0 < energy x) :
    dot (unitVec x) (unitVec y) = cosine x y := by
  simp only [dot, unitVec, div_mul_div_comm, ← Finset.sum_div, cosine, sqrt_mul hx.le]

lemma unit_unit {x : I → ℝ} (hx : 0 < energy x) :
    dot (unitVec x) (unitVec x) = 1 := by
  rw [dot_unit hx]
  unfold cosine
  simp_rw [← sq]
  change energy x / √(energy x ^ 2) = 1
  rw [sqrt_sq hx.le, div_self hx.ne']

theorem one_block (Y : Unit → ℝ → ℝ) :
    BlockBound Y (fun _ => 1 / 8) rate := by
  intro w hw ε L δ hε hL hδ
  let C := (ε + L + w ()) * (1 + 1 / 8) ^ 2 / (ε * (1 / 8) ^ 2)
  have hc : 0 ≤ C := by have := hw (); unfold C; positivity
  filter_upwards [absorb_size hc hδ, eventually_gt_atTop 0] with n he hn
  intro I W _ _ hI z B hp hB hd ho
  subst n
  let v := fun x i => Y () (z x i)
  have hv (x : W) : 0 < energy (v x) := hp () x
  let u := fun x => unitVec (v x)
  have hu (x : W) : dot (u x) (u x) = 1 := unit_unit (hv x)
  have hg (x y : W) (h : x ≠ y) :
      ε + B x y + w () * (dot (u x) (u y) - 1 / 8) ≤ 0 := by
    unfold u
    rw [dot_unit (hv x)]
    simpa [v] using ho x y h
  have hh := sphere_card (by norm_num : (0 : ℝ) < 1 / 8) u hu (by exact_mod_cast hn)
    (size (Fintype.card I)) (size_threshold _) hε hL.le (hw ()).le hB hd hg
  apply le_trans _ he
  unfold C
  rw [div_div, mul_assoc ε]
  exact hh

end BrightABC.Sphere
