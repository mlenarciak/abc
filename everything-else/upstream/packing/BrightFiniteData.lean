import BrightPolynomial
import BrightFlowProjection
import BrightCompression

/-!
# Reduction to finite arithmetic certificates
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

variable {J : Type}

structure Data (J : Type) where
  D : PC
  V : PC
  P : PC
  Y : J → PC

namespace Data

variable (d : Data J)

def tests : Tests J where
  Y j := (d.Y j).val
  dY j := (d.Y j).diff.val
  deriv j := (d.Y j).deriv
  cont j := (d.Y j).diff.continuous

def metric (i j : J) : Fr :=
  (d.V.mul ((d.Y i).diff.mul (d.Y j).diff)).avg

def mass (i : J) : Fr :=
  (d.D.mul ((d.Y i).mul (d.Y i))).avg

def centered (i : J) : Fr :=
  (d.P.mul (d.Y i).diff).avg.sub (d.Y i).atOne

structure Fits (m : Model) : Prop where
  density : d.D.val = m.D
  scale : d.V.val = m.V
  cum : d.P.val = m.P

variable {d} {m : Model}

lemma Fits.metric_eq (h : d.Fits m) (i j : J) :
    d.tests.metric m i j = (d.metric i j).val := by
  simp only [Tests.metric, metric, ← PC.integral, PC.val_mul, h.scale, tests]

lemma Fits.mass_eq (h : d.Fits m) (i : J) :
    d.tests.mass m i = (d.mass i).val := by
  simp only [Tests.mass, mass, ← PC.integral, PC.val_mul, h.density, tests, sq]

lemma Fits.centered_eq (h : d.Fits m) (i : J) :
    d.tests.meanTest m i - d.tests.Y i 1 = (d.centered i).val := by
  simp only [Tests.meanTest, centered, Fr.val_sub, ← PC.integral, PC.val_mul, h.cum,
    tests, PC.val_one]

lemma Fits.valid [LinearOrder J] (h : d.Fits m)
    (he : ∀ i, 0 < (d.metric i i).n) (hm : ∀ i, 0 < (d.mass i).n)
    (hc : ∀ i, (d.centered i).n = 0)
    (ho : ∀ i j, i < j → (d.metric i j).n = 0) : d.tests.Valid m := by
  have hoff (i j : J) (hij : i < j) : d.tests.metric m i j = 0 := by
    rw [h.metric_eq, Fr.val, ho i j hij, Int.cast_zero, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [h.metric_eq]
    exact Fr.val_pos (he i)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hoff i j hlt
    rw [← hoff j i hgt]
    unfold Tests.metric
    simp_rw [mul_comm (d.tests.dY i _) (d.tests.dY j _)]
  · intro i
    apply sub_eq_zero.mp
    rw [h.centered_eq, Fr.val, hc, Int.cast_zero, zero_div]
  intro i
  rw [h.mass_eq]
  exact Fr.val_pos (hm i)

lemma Fits.weight_le (h : d.Fits m) (hv : d.tests.Valid m)
    (L : J → Fr) (hw : ∀ i, ((L i).mul (d.metric i i)).le (d.mass i))
    (i : J) : (L i).val ≤ d.tests.weight m i := by
  apply (le_div_iff₀ (hv.energy i)).mpr
  rw [h.metric_eq, h.mass_eq, ← Fr.val_mul]
  exact Fr.val_le (hw i)

theorem block [Fintype J] (d : Data J) (m : Model) (w : Compress.Weight)
    (j : J → ℕ) (hY : ∀ i, (d.Y i).xs.length - 1 ≤ j i)
    {a ρ : J → ℝ} (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < ρ i)
    (hs : ∀ i, ρ i ^ 2 * (1 + 2 * a i) ^ 2 < 4 * a i * (1 + a i)) :
    BlockBound (d.tests.normY m) ρ (Compress.rate w j a) := by
  let Y := fun i => (d.Y i).poly * Polynomial.C (d.tests.norm m i)⁻¹
  have hd (i : J) : (Y i).natDegree ≤ j i := by
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, add_zero]
    exact (d.Y i).degree.trans (hY i)
  have he : (fun i t => (Y i).eval t) = d.tests.normY m := by
    funext i t
    simp only [Y, Polynomial.eval_mul, PC.poly_eval, Polynomial.eval_C,
      Tests.normY, div_eq_mul_inv]
    rfl
  rw [← he]
  exact Compress.block w j Y hd ha hr hs

end Data

end BrightABC.Quantile
