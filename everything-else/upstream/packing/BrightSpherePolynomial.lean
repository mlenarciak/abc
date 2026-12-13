import BrightPowerGram

/-!
# A positive polynomial majorant for the spherical comparison

For r > 0 and k = 2m take P(t) = (t+r)^2 t^k. If r² ≤ (k+1)/(n+k)
then P, (t-r)P and P minus a controlled positive constant all give
positive semidefinite kernels. This avoids a rank estimate.
-/

noncomputable section
open Real MeasureTheory Filter Topology
open scoped MatrixOrder

namespace BrightABC.Sphere

variable {W I : Type}

def Pos (K : W → W → ℝ) : Prop := (Matrix.of K).PosSemidef

theorem Pos.add {K H : W → W → ℝ} (h : Pos K) (g : Pos H) :
    Pos (fun x y => K x y + H x y) :=
  Matrix.PosSemidef.add h g

theorem Pos.mul {K H : W → W → ℝ} (h : Pos K) (g : Pos H) :
    Pos (fun x y => K x y * H x y) :=
  Matrix.PosSemidef.hadamard h g

theorem Pos.scale {K : W → W → ℝ} (h : Pos K) {c : ℝ} (hc : 0 ≤ c) :
    Pos (fun x y => c * K x y) :=
  Matrix.PosSemidef.smul h hc

theorem Pos.congr {K H : W → W → ℝ} (h : Pos K) (e : ∀ x y, K x y = H x y) :
    Pos H := (funext fun x => funext (e x) : K = H) ▸ h

theorem Pos.mass [Fintype W] {K : W → W → ℝ} (h : Pos K) :
    0 ≤ ∑ x, ∑ y, K x y := by
  unfold Pos at h
  simpa [dotProduct, Matrix.mulVec] using h.dotProduct_mulVec_nonneg (fun _ => 1)

theorem pos_const [Fintype W] {c : ℝ} (hc : 0 ≤ c) : Pos (fun _ _ : W => c) := by
  have hh : Pos (fun _ _ : W => (1 : ℝ)) := by
    unfold Pos
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : W => (1 : ℝ)) using 1
    ext x y
    simp [Matrix.vecMulVec_apply]
  simpa only [mul_one] using hh.scale hc

def coeff (n m : ℕ) : ℝ :=
  ∏ l ∈ Finset.range m, (2 * (l : ℝ) + 1) / (n + 2 * (l : ℝ))

lemma coeff_pos {n : ℕ} (hn : 0 < (n : ℝ)) (m : ℕ) : 0 < coeff n m := by
  unfold coeff
  exact Finset.prod_pos fun i _ => by positivity

variable [Fintype W] [Fintype I]

lemma power_pos (u : W → I → ℝ) (k : ℕ) : Pos (fun x y => dot (u x) (u y) ^ k) :=
  powers u k

theorem power_const (u : W → I → ℝ) (hu : ∀ x, dot (u x) (u x) = 1)
    (hn : 0 < (Fintype.card I : ℝ)) (m : ℕ) :
    Pos (fun x y => dot (u x) (u y) ^ (2 * m) - coeff (Fintype.card I) m) := by
  induction m with
  | zero =>
    simp only [coeff, mul_zero, pow_zero, Finset.range_zero, Finset.prod_empty]
    exact pos_const (by norm_num)
  | succ m ih =>
    let b := ((2 * m : ℕ) + (1 : ℝ)) / (Fintype.card I + ((2 * m : ℕ) : ℝ))
    have hb : 0 ≤ b := by unfold b; positivity
    have hh : Pos (fun x y => dot (u x) (u y) ^ (2 * m + 2) -
        b * dot (u x) (u y) ^ (2 * m)) := power_gap u hu hn (2 * m)
    refine (hh.add (ih.scale hb)).congr ?_
    intro x y
    unfold coeff b
    rw [Finset.prod_range_succ, Nat.mul_succ]
    push_cast
    ring

def poly (r : ℝ) (m : ℕ) (t : ℝ) : ℝ := (t + r) ^ 2 * t ^ (2 * m)

lemma poly_nonneg (r : ℝ) (m : ℕ) (t : ℝ) : 0 ≤ poly r m t := by
  unfold poly
  rw [pow_mul]
  positivity

lemma linear_pos {r : ℝ} (hr : 0 ≤ r) (u : W → I → ℝ) :
    Pos (fun x y => dot (u x) (u y) + r) := by
  simpa only [pow_one] using (power_pos u 1).add (pos_const hr)

lemma poly_pos {r : ℝ} (hr : 0 ≤ r) (u : W → I → ℝ) (m : ℕ) :
    Pos (fun x y => poly r m (dot (u x) (u y))) := by
  have hh := linear_pos hr u
  simpa only [poly, sq] using (hh.mul hh).mul (power_pos u (2 * m))

lemma poly_tilt {r : ℝ} (hr : 0 ≤ r)
    (u : W → I → ℝ) (hu : ∀ x, dot (u x) (u x) = 1)
    (hn : 0 < (Fintype.card I : ℝ)) (m : ℕ)
    (hs : r ^ 2 ≤ ((2 * m : ℕ) + (1 : ℝ)) / (Fintype.card I + ((2 * m : ℕ) : ℝ))) :
    Pos (fun x y => (dot (u x) (u y) - r) * poly r m (dot (u x) (u y))) := by
  have hh : Pos (fun x y => dot (u x) (u y) ^ (2 * m + 2) -
      (((2 * m : ℕ) + (1 : ℝ)) / (Fintype.card I + ((2 * m : ℕ) : ℝ))) *
        dot (u x) (u y) ^ (2 * m)) := power_gap u hu hn (2 * m)
  have he := hh.add ((power_pos u (2 * m)).scale (sub_nonneg.mpr hs))
  refine ((linear_pos hr u).mul he).congr ?_
  intro x y
  unfold poly
  rw [pow_add]
  ring

lemma poly_const {r : ℝ} (hr : 0 ≤ r)
    (u : W → I → ℝ) (hu : ∀ x, dot (u x) (u x) = 1)
    (hn : 0 < (Fintype.card I : ℝ)) (m : ℕ) :
    Pos (fun x y => poly r m (dot (u x) (u y)) -
      r ^ 2 * coeff (Fintype.card I) m) := by
  have h := (power_const u hu hn m).scale (sq_nonneg r)
  have h' := (power_pos u (2 * m + 1)).scale (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
  refine ((h.add h').add (power_pos u (2 * m + 2))).congr ?_
  intro x y
  unfold poly
  rw [pow_add, pow_add _ _ 2]
  ring

/-- The extra 1 permits the empty code without a separate case. -/
theorem sphere_card {r ε L w : ℝ} (hr : 0 < r)
    (u : W → I → ℝ) (hu : ∀ x, dot (u x) (u x) = 1)
    (hn : 0 < (Fintype.card I : ℝ)) (m : ℕ)
    (hs : r ^ 2 ≤ ((2 * m : ℕ) + (1 : ℝ)) / (Fintype.card I + ((2 * m : ℕ) : ℝ)))
    (hε : 0 < ε) (hL : 0 ≤ L) (hw : 0 ≤ w) {B : Matrix W W ℝ}
    (hB : B.PosSemidef) (hd : ∀ x, B x x ≤ L)
    (ho : ∀ x y, x ≠ y → ε + B x y + w * (dot (u x) (u y) - r) ≤ 0) :
    (Fintype.card W : ℝ) ≤ 1 +
      (ε + L + w) * (1 + r) ^ 2 / (ε * (r ^ 2 * coeff (Fintype.card I) m)) := by
  let c := ε * (r ^ 2 * coeff (Fintype.card I) m)
  let A := (ε + L + w) * (1 + r) ^ 2
  have hc : 0 < c := mul_pos hε (mul_pos (sq_pos_of_pos hr) (coeff_pos hn m))
  have hA : 0 ≤ A := by unfold A; positivity
  let K := fun x y =>
    (ε + B x y + w * (dot (u x) (u y) - r)) * poly r m (dot (u x) (u y)) - c
  have hk : Pos K := by
    have hh : Pos (fun x y => B x y) := hB
    have h₁ := (poly_const hr.le u hu hn m).scale hε.le
    have h₂ := hh.mul (poly_pos hr.le u m)
    have h₃ := (poly_tilt hr.le u hu hn m hs).scale hw
    refine ((h₁.add h₂).add h₃).congr ?_
    intro x y
    unfold K c
    ring
  have hkdiag (x : W) : K x x ≤ A := by
    unfold K A poly
    rw [hu x, one_pow, mul_one]
    apply (sub_le_self _ hc.le).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [hd x, mul_nonneg hw hr.le]
  have hkoff (x y : W) (h : x ≠ y) : c + K x y ≤ 0 := by
    unfold K
    linarith [mul_nonpos_of_nonpos_of_nonneg (ho x y h)
      (poly_nonneg r m (dot (u x) (u y)))]
  have he := BrightABC.rankin (B := Matrix.of K) hk hkdiag hkoff hc hA
  rwa [add_div, div_self hc.ne'] at he

end BrightABC.Sphere
