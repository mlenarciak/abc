import BrightRank

/-! Several polynomial tests with one positive semidefinite remainder. -/

open Matrix
open scoped Matrix
noncomputable section
namespace BrightABC.Rank
variable {W J : Type} [Fintype W]

def combine (K : J → Matrix W W ℝ) (s : Finset J) : Matrix W W ℝ :=
  Matrix.of fun x y => ∏ i ∈ s, K i x y

lemma combine_psd (K F : J → Matrix W W ℝ) (B : Matrix W W ℝ)
    (hB : B.PosSemidef) (hK : ∀ i, (K i).PosSemidef)
    (hF : ∀ i, (F i ⊙ K i).PosSemidef) (s : Finset J) :
    (combine K s).PosSemidef ∧
    ((B + ∑ i ∈ s, F i) ⊙ combine K s).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · convert posSemidef_vecMulVec_self_star (fun _ : W => (1 : ℝ)) using 1
      ext x y
      simp [combine, vecMulVec]
    · convert hB using 1
      ext x y
      simp [combine]
  | @insert j s hj ih =>
    rw [show combine K (insert j s) = K j ⊙ combine K s by
      ext x y; simp [combine, hj]]
    constructor
    · exact (hK j).hadamard ih.1
    · convert ((hF j).hadamard ih.1).add ((hK j).hadamard ih.2) using 1
      ext x y
      rw [Finset.sum_insert hj]
      simp only [hadamard_apply, Matrix.add_apply]
      ring

theorem combined_size [Fintype J] {ε C : ℝ} (hε : 0 < ε)
    (K F : J → Matrix W W ℝ) (B : Matrix W W ℝ)
    (hB : B.PosSemidef) (hK : ∀ i, (K i).PosSemidef)
    (hF : ∀ i, (F i ⊙ K i).PosSemidef)
    (hD : ∀ i x, K i x x = 1)
    (hg : ∀ x, ε + B x x + ∑ i, F i x x ≤ C)
    (ho : ∀ x y, x ≠ y → ε + B x y + ∑ i, F i x y ≤ 0) :
    ε * Fintype.card W ≤ C * (combine K Finset.univ).rank := by
  let T := combine K Finset.univ
  let G := Matrix.of fun x y => (ε + B x y + ∑ i, F i x y) * T x y ^ 2
  obtain ⟨h, p⟩ := combine_psd K F B hB hK hF Finset.univ
  have he (x : W) : T x x = 1 := by simp [T, combine, hD]
  refine code_size hε h.isHermitian he (G := G) ?_ ?_ ?_
  · convert p.hadamard h using 1
    ext x y
    simp only [G, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply,
      Matrix.add_apply, Matrix.sum_apply, T]
    ring
  · intro x
    simpa [G, he] using hg x
  · intro x y hxy
    exact mul_nonpos_of_nonpos_of_nonneg (ho x y hxy) (sq_nonneg _)

end BrightABC.Rank
