import BrightHarmonicStep

/-!
# Monic spherical recurrence by feature raising
-/

noncomputable section
open Real MeasureTheory Filter Topology
open BrightABC.Sphere

namespace BrightABC.Harmonic

def width (n k : ℕ) : ℝ := (n : ℝ) + 2 * k - 2

def beta (n k : ℕ) : ℝ :=
  (k : ℝ) * (n + (k : ℝ) - 3) / (width n k * (width n k - 2))

lemma width_succ (n k : ℕ) : width n (k+1) = width n k + 2 := by
  unfold width
  push_cast
  ring

lemma width_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) : 2 < width n k := by
  unfold width
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma beta_one {n : ℕ} (hn : 3 ≤ n) : beta n 1 = (n : ℝ)⁻¹ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) - 2 ≠ 0 := by linarith
  unfold beta width
  push_cast
  rw [show (n : ℝ) + 2 * 1 - 2 = n by ring, show (n : ℝ) + 1 - 3 = n - 2 by ring]
  field_simp

lemma beta_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) : 0 < beta n k := by
  have hw := width_pos hn hk
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))

lemma beta_step {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    width n (k+1) * beta n (k+1) =
      1 + (width n k - 2) * beta n k := by
  have hw := width_pos hn hk
  have h₁ : 0 < width n k := by linarith
  have h₂ : 0 < width n k - 2 := by linarith
  unfold beta
  rw [width_succ, add_sub_cancel_right]
  push_cast
  field_simp
  unfold width
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

structure State (k : ℕ) (K V : Kernel I) : Prop where
  gram : Gram K
  prev : Gram V
  e : ∀ x y, euler K x y = k * K x y
  pe : ∀ x y, euler V x y = ((k : ℝ) - 1) * V x y
  l : ∀ x y, lower K x y =
    width (Fintype.card I) k * beta (Fintype.card I) k * dot y y * V x y
  m : ∀ x y, mixed K x y =
    width (Fintype.card I) k ^ 2 * beta (Fintype.card I) k * V x y
  pl : ∀ x y, dot x x * lower V x y =
    (width (Fintype.card I) k - 2) * (dot x y * V x y - K x y)
  pm : ∀ x y, dot x x * dot y y * mixed V x y =
    (width (Fintype.card I) k - 2) ^ 2 * (dot x y * V x y - K x y)

omit [DecidableEq I] [Fintype I] in
lemma Gram.one : Gram (fun _ _ : I → ℝ => 1) :=
  ⟨Unit, inferInstance, (fun _ _ => 1), (fun _ => Poly.const 1), by simp⟩

omit [DecidableEq I] in
lemma Gram.dot : Gram (fun x y : I → ℝ => Sphere.dot x y) :=
  ⟨I, inferInstance, (fun i x => x i), Poly.coord, fun _ _ => rfl⟩

lemma start (hn : 3 ≤ Fintype.card I) :
    State 1 (fun x y : I → ℝ => dot x y) (fun _ _ => 1) := by
  have hn' : (3 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hp : (Fintype.card I : ℝ) ≠ 0 := by linarith
  have he : width (Fintype.card I) 1 = Fintype.card I := by simp [width]
  refine ⟨Gram.dot, Gram.one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [euler, dx, D_dot, Nat.cast_one, one_mul]
    rfl
  · intro x y
    simp [euler, dx, D_const]
  · intro x y
    simp only [lower, dx, D_dot, he, beta_one hn, mul_inv_cancel₀ hp, one_mul, mul_one]
    rfl
  · intro x y
    simp only [mixed, dd, dx, D_dot, D_coord, he, beta_one hn]
    simp
    field_simp
  · intro x y
    simp [lower, dx, D_const]
  · intro x y
    simp [mixed, dd, dx, D_const]

lemma State.next {k : ℕ} {K V : Kernel I} (s : State k K V)
    (hn : 3 ≤ Fintype.card I) (hk : 1 ≤ k) :
    State (k + 1) (step K V (beta (Fintype.card I) k)) K := by
  have hd : 0 < width (Fintype.card I) k := by linarith [width_pos hn hk]
  refine ⟨s.gram.step s.prev hd s.l s.m, s.gram, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [step_euler s.gram s.prev, s.e, s.pe]
    unfold step
    push_cast
    ring
  · intro x y
    rw [s.e]
    push_cast
    ring
  · intro x y
    rw [step_lower s.gram s.prev, s.l, beta_step hn hk]
    linear_combination -beta (Fintype.card I) k * dot y y * s.pl x y
  · intro x y
    rw [step_mixed s.gram s.prev, s.e, s.e, s.gram.symm x y, s.m,
      sq (width (Fintype.card I) (k+1)), mul_assoc (width (Fintype.card I) (k+1)), beta_step hn hk, width_succ]
    have he := s.pl y x
    rw [dot_comm y x, s.prev.symm x y, s.gram.symm x y] at he
    have hh : (Fintype.card I : ℝ) + 2 * k = width (Fintype.card I) k + 2 := by
      unfold width
      ring
    linear_combination K x y * hh - beta (Fintype.card I) k *
      (2 * he + 2 * s.pl x y + s.pm x y)
  · intro x y
    rw [s.l, width_succ]
    unfold step
    ring
  · intro x y
    rw [s.m, width_succ]
    unfold step
    ring

def zonal (I : Type) [Fintype I] : ℕ → Kernel I
  | 0 => fun _ _ => 1
  | 1 => fun x y => dot x y
  | k + 2 => step (zonal I (k+1)) (zonal I k) (beta (Fintype.card I) (k+1))

lemma zonal_state (hn : 3 ≤ Fintype.card I) (k : ℕ) :
    State (k+1) (zonal I (k+1)) (zonal I k) := by
  induction k with
  | zero => exact start hn
  | succ k ih =>
    rw [zonal]
    exact ih.next hn (by omega)

omit [DecidableEq I] in
theorem zonal_gram (hn : 3 ≤ Fintype.card I) (k : ℕ) : Gram (zonal I k) := by
  classical
  exact (zonal_state hn k).prev

end BrightABC.Harmonic
