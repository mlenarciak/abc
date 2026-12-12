import ShellRank

/-!
Amortizing the divisibility from separated column blocks.

In a chain of full-rank column lattices (pad the columns when rank drops),
write Z i for the basis at stage i, and A i for the inclusion in these
coordinates. The determinant of the last column selection pays for
all losses of rank together. This proof works in any integral subring
of a field, including the localization of the integers at one prime.
-/

namespace ShellLattice

open Matrix Finset

variable {R K m n : Type*} [CommRing R] [Field K]
variable [Fintype m]

/-- Every inclusion of column spans gives an integral transition, using
the same ring for coordinates and for matrix entries. -/
theorem transition {M N : Matrix m m R}
    (h : ∀ i, N.col i ∈ Submodule.span R (Set.range M.col)) :
    ∃ B : Matrix m m R, M * B = N := by
  have he (i : m) : ∃ v, M.mulVec v = N.col i := by
    have h' := h i
    rw [← Matrix.range_mulVecLin] at h'
    exact h'
  choose v hv using he
  refine ⟨Matrix.of fun j i => v i j, ?_⟩
  ext j i
  exact congrFun (hv i) j

variable [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Only one terminal determinant occurs, even for arbitrarily many
different separations, changes of basis and rank defects. -/
theorem separated_chain (f : R →+* K) (hf : Function.Injective f)
    (A Z : ℕ → Matrix m m R) (B : ℕ → Matrix m n R)
    (C : ℕ → Matrix n m R) (D : ℕ → Matrix n n R)
    (p : R) (w k : ℕ → ℕ) (N : ℕ)
    (step : ∀ i < N, Z i * A i = Z (i+1))
    (bounds : ∀ i < N,
      ((fromBlocks (A i) (B i) (p^(w i) • C i) (D i)).map f).rank + k i ≤
        Fintype.card (m ⊕ n)) :
    p^(∑ i ∈ range N, w i * k i) ∣
        (Z N).det * ∏ i ∈ range N, (D i).det := by
  induction N with
  | zero => simp
  | succ N ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
                    (fun i hi => bounds i (Nat.lt_succ_of_lt hi))
    have last := ShellRank.block_rank_defect f hf (A N) (B N) (C N) (D N) p
      (w N) (k N) (bounds N (by omega))
    rw [sum_range_succ, pow_add, prod_range_succ, ← step N (by omega), det_mul]
    convert mul_dvd_mul prev last using 1
    ac_rfl

/-- The basis at the final stage can be replaced by any square column
selection it spans. -/
theorem terminal_selection {X Y : Matrix m m R} {d b : R}
    (hy : ∀ i, Y.col i ∈ Submodule.span R (Set.range X.col))
    (h : d ∣ X.det * b) : d ∣ Y.det * b := by
  obtain ⟨B, rfl⟩ := transition hy
  rw [det_mul, mul_right_comm]
  exact dvd_mul_of_dvd_left h _

end ShellLattice
