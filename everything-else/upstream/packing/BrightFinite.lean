import BrightParity
import BrightHadamard

/-! A finite-dimensional compressed polynomial bound for a multiblock code. -/
open Matrix
open scoped Matrix
noncomputable section
namespace BrightABC.Compress

variable {W I J : Type} [Fintype W] [Fintype J] [Fintype I]

def corr (u : W → I → ℝ) (x y : W) : ℝ :=
  dotCol u y x / Real.sqrt (normSq u x * normSq u y)

omit [Fintype W] in
lemma corr_self {u : W → I → ℝ} (x : W) (h : 0 < normSq u x) :
    corr u x x = 1 := by
  have he : dotCol u x x = normSq u x := by simp [dotCol, normSq, pow_two]
  rw [corr, he, Real.sqrt_mul_self h.le, div_self h.ne']

theorem finite_code {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (w : Weight) (z : W → I → ℝ) (j d : J → ℕ)
    (Y P : J → Polynomial ℝ)
    (hY : ∀ i, (Y i).natDegree ≤ j i) (hP : ∀ i, (P i).natDegree ≤ d i)
    (h1 : ∀ i, (P i).eval 1 = 1)
    (u : J → W → I → ℝ)
    (hu : ∀ i x k, u i x k = (Y i).eval (z x k))
    (hne : ∀ i x, 0 < normSq (u i) x)
    (a ρ : J → ℝ) (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 ≤ ρ i)
    (B : Matrix W W ℝ) (hB : B.PosSemidef) (hg : ∀ x, B x x ≤ L)
    (ho : ∀ x y, x ≠ y → ε + B x y + ∑ i, a i * (corr (u i) x y - ρ i) ≤ 0)
    (hK : ∀ i, (Matrix.of fun x y => (P i).eval (corr (u i) x y)).PosSemidef)
    (hF : ∀ i, (Matrix.of fun x y =>
       (corr (u i) x y - ρ i) * (P i).eval (corr (u i) x y)).PosSemidef) :
    ε * Fintype.card W * (∏ i, w.r (j i) ^ d i) ≤
      (ε + L + ∑ i, a i) * (2 ^ Fintype.card J * w.Z ^ Fintype.card I) := by

  let K (i : J) := Matrix.of fun x y => (P i).eval (corr (u i) x y)
  let F (i : J) := Matrix.of fun x y => a i * (corr (u i) x y - ρ i)
  have he (i : J) : (F i ⊙ K i).PosSemidef := by
    convert (hF i).smul (ha i).le using 1
    ext x y
    simp [F, K, mul_assoc]
  have hd (i : J) (x : W) : K i x x = 1 := by
    simp [K, corr_self _ (hne i x), h1]
  have hc (x : W) : ε + B x x + ∑ i, F i x x ≤ ε + L + ∑ i, a i := by
    refine add_le_add (add_le_add le_rfl (hg x)) (Finset.sum_le_sum (fun i _ => ?_))
    change a i * (corr (u i) x x - ρ i) ≤ a i
    rw [corr_self _ (hne i x)]
    exact mul_le_of_le_one_right (ha i).le (sub_le_self 1 (hr i))
  have hs := Rank.combined_size hε K F B hB hK he hd hc ho
  have hp := rank_polynomial w z j d Y P hY hP u hu hne (Rank.combine K Finset.univ)
    (fun _ _ => rfl)
  have hm := Finset.prod_pos (s := Finset.univ) fun i _ => pow_pos (w.pos (j i)) (d i)
  have ht := Finset.sum_nonneg (s := Finset.univ) fun i _ => (ha i).le
  exact (mul_le_mul_of_nonneg_right hs hm.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity))

end BrightABC.Compress
