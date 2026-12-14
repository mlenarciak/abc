import IntegerTable

/-!
# Transporting the initial tables from naturals to reals

Only bounds on the supplied rank weights and on the first few section
degrees remain as mathematical inputs. No information about their later
averages is assumed.
-/

noncomputable section

namespace ABCHeight.Descent.Check

def val (x : ℕ) : ℝ := x / (unit:ℝ)

theorem val_monotone : Monotone val := by
  intro i j h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [unit])

theorem val_add (i j : ℕ) : val (i+j) = val i + val j := by
  simp [val, add_div]

theorem val_mul (i j : ℕ) : val (i*j) = (i:ℝ)*val j := by
  simp [val, mul_div_assoc]

theorem up_upper (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ up x y * y := by
  have hh := Nat.mod_add_div (x+y-1) y
  have hm := Nat.mod_lt (x+y-1) hy
  unfold up
  rw [Nat.mul_comm]
  omega

theorem val_up (x : ℕ) {y : ℕ} (hy : 0 < y) :
    val x / y ≤ val (up x y) := by
  apply (div_le_iff₀ (by exact_mod_cast hy : (0:ℝ) < y)).mpr
  rw [mul_comm, ← val_mul, Nat.mul_comm]
  exact val_monotone (up_upper x hy)

variable {v : Profile} {a e base z i : ℕ}

theorem rows_get (h : rows v a e base = true) (hi : i ≤ base) :
    weight v i ≤ a*i + e ∧ (2 ≤ i → output v i (average v i) < 100*unit) := by
  have hh : row v a e i = true := by
    induction base with
    | zero =>
      rw [show i = 0 by omega]
      exact h
    | succ k ih =>
      rw [rows, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hi with he | hl
      · exact he.symm ▸ h.2
      · exact ih h.1 (by omega)
  simpa only [row, decide_eq_true_eq] using hh

def T (v : Profile) (i : ℕ) := val (weight v i)
def U (v : Profile) (i : ℕ) := val (prior v i)
def R (v : Profile) (i : ℕ) := val (average v i)

theorem bound_upper (v : Profile) (hi : 2 ≤ i) :
    bound (U v) (T v) (R v) i ≤ val (output v i (average v i)) := by
  have hh := val_up (2 * weight v i) (show 0 < i by omega)
  rw [val_mul, Nat.cast_ofNat] at hh
  unfold output
  rw [val_monotone.map_min, val_add]
  exact min_le_min le_rfl (add_le_add le_rfl hh)

theorem average_step (v : Profile) (hi : 2 ≤ i) :
    R v i + (bound (U v) (T v) (R v) i - R v i) / ((i:ℝ)+1) ≤ R v (i+1) := by
  have hn : average v (i+1) = next v i (average v i) := by
    obtain ⟨j, hj⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    rw [hj, average]
  have hs := val_up (i * average v i + output v i (average v i)) (Nat.succ_pos i)
  rw [val_add, val_mul, Nat.cast_succ] at hs
  rw [show R v (i+1) = val (average v (i+1)) from rfl, hn]
  refine le_trans ?_ hs
  apply (le_div_iff₀ (by positivity)).mpr
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  have he : val (average v i) = R v i := rfl
  rw [he]
  linarith only [bound_upper v hi]

theorem table_of_passes {F : ℕ → ℝ → Prop}
    (h : passes v a e base z)
    (hs : ∀ i ≤ base, ∀ L, F i L → L ≤ T v i) :
    Table F (T v) (U v) (R v) base (val a) (val e)
      (val (v.initial*100000)) (val z) := by
  refine ⟨h.1, le_rfl, hs, ?_, ?_, fun _ hi _ => average_step v hi, val_monotone h.2.2⟩
  · intro j hj
    have hh := val_monotone (rows_get h.2.1 hj).1
    rw [val_add, Nat.mul_comm, val_mul, mul_comm] at hh
    exact hh
  intro j hj hj'
  refine lt_of_le_of_lt (bound_upper v hj) ?_
  have hi := (rows_get h.2.1 hj').2 hj
  apply (div_lt_iff₀ (by norm_num [unit] : (0:ℝ) < unit)).mpr
  exact_mod_cast hi

end ABCHeight.Descent.Check
