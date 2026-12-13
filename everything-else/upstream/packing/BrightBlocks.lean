import BrightTypical

/-!
# From a one-dimensional distance identity to a spherical code

The scalar kernel represents the residual after projecting finitely
many coordinate functions. The finite code theorem is a separate
hypothesis. This module handles the empirical normalizations, the
strict separation margin and the positive semidefinite residual.
-/

noncomputable section
open Real MeasureTheory Filter Topology
open scoped MatrixOrder

namespace BrightABC

variable {I J W : Type} [Fintype I] [Fintype J]

def energy (u : I → ℝ) : ℝ := ∑ i, u i ^ 2

def cosine (u v : I → ℝ) : ℝ :=
  (∑ i, u i * v i) / √(energy u * energy v)

lemma normalized_dot {u v : I → ℝ} {a e : ℝ} (he : 0 < e) (ha : e < a)
    (hu : |energy u - a| < e) (hv : |energy v - a| < e) :
    a * cosine u v ≤ (∑ i, u i * v i) + e := by
  let d := √(energy u * energy v)
  have hlo : a - e ≤ d := by
    have hu' : a - e ≤ energy u := by linarith [(abs_lt.mp hu).1]
    have hv' : a - e ≤ energy v := by linarith [(abs_lt.mp hv).1]
    have hc : 0 < a - e := by linarith
    calc
      _ = √((a - e) * (a - e)) := by rw [← sq, sqrt_sq hc.le]
      _ ≤ _ := sqrt_le_sqrt (mul_le_mul hu' hv' hc.le (hc.trans_le hu').le)
  have hd : 0 < d := lt_of_lt_of_le (by linarith) hlo
  have hhi : d ≤ a + e := by
    have hu' : energy u ≤ a + e := by linarith [(abs_lt.mp hu).2]
    have hv' : energy v ≤ a + e := by linarith [(abs_lt.mp hv).2]
    have hv0 : 0 ≤ energy v := Finset.sum_nonneg fun i _ => sq_nonneg _
    apply sqrt_le_iff.mpr
    rw [sq]
    exact ⟨by linarith, mul_le_mul hu' hv' hv0 (by linarith)⟩
  have hsq : (∑ i, u i * v i) ^ 2 ≤ d ^ 2 := by
    have hu0 : 0 ≤ energy u := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hv0 : 0 ≤ energy v := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [show d = _ from rfl, sq_sqrt (mul_nonneg hu0 hv0)]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ u v
  have hc : |cosine u v| ≤ 1 := by
    change |(∑ i, u i * v i) / d| ≤ 1
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_pos hd)
  have hdev : |a - d| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : (a - d) * cosine u v ≤ e := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hdev hc (abs_nonneg _) he.le).trans_eq (mul_one e)
  have hdot : d * cosine u v = ∑ i, u i * v i := mul_div_cancel₀ _ hd.ne'
  linarith

/-- Abstract spherical bound for finitely many functions of a common
scalar per position. A polynomial-kernel estimate can supply this
when the coordinate functions have prescribed degrees. -/
def BlockBound (Y : J → ℝ → ℝ) (ρ : J → ℝ) (R : ℝ) : Prop :=
  ∀ (w : J → ℝ), (∀ j, 0 < w j) → ∀ (ε L δ : ℝ), 0 < ε → 0 < L → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ (I W : Type) [Fintype I] [Fintype W],
      Fintype.card I = n → ∀ (z : W → I → ℝ) (B : Matrix W W ℝ),
      (∀ j x, 0 < energy (fun i => Y j (z x i))) →
      B.PosSemidef → (∀ x, B x x ≤ L) →
      (∀ x y, x ≠ y → ε + B x y +
        ∑ j, w j * (cosine (fun i => Y j (z x i)) (fun i => Y j (z y i)) - ρ j) ≤ 0) →
      (Fintype.card W : ℝ) ≤ exp (n * (R + δ))

/-- The factor 1/√M_j can be included in the coordinate function Y_j. -/
structure Chart (J : Type) where
  density : ℝ → ℝ
  code : ℝ → ℝ
  Y : J → ℝ → ℝ
  residual : ℝ → ℝ → ℝ
  H : ℝ
  A : ℝ
  w : J → ℝ

namespace Chart

variable (d : Chart J)

def total (x : ℝ) : ℝ := d.residual x x + ∑ j, d.Y j (d.code x) ^ 2

def stat : J ⊕ Bool → ℝ → ℝ
  | .inl j => fun x => d.Y j (d.code x) ^ 2 - d.w j
  | .inr true => fun x => d.total x - d.A
  | .inr false => fun x => -log (d.density x) - d.H

def cost (ρ : J → ℝ) : ℝ := 2 * (d.A - ∑ j, d.w j * ρ j)

def Good (e : ℝ) (x : I → ℝ) := Typical d.density d.stat e x

structure Valid : Prop where
  density : Density d.density
  centered : ∀ j, Centered d.density (d.stat j)
  positive : ∀ j, 0 < d.w j
  nonneg : 0 ≤ d.A
  psd : ∀ (W : Type) [Fintype W] (x : W → ℝ), (∀ i, 0 < d.density (x i)) →
    (Matrix.of fun i j => d.residual (x i) (x j)).PosSemidef
  distance : ∀ x y, 0 < d.density x → 0 < d.density y →
    |x - y| = d.total x + d.total y -
      2 * (d.residual x y + ∑ j, d.Y j (d.code x) * d.Y j (d.code y))

def vector (x : I → ℝ) (j : J) (i : I) := d.Y j (d.code (x i))

def remainder (x : W → I → ℝ) : Matrix W W ℝ :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, Matrix.of (fun v w => d.residual (x v i) (x w i))

variable {d} {e : ℝ}

lemma Good.total_bound {x : I → ℝ} (h : d.Good e x) :
    ∑ i, d.total (x i) ≤ Fintype.card I * (d.A + e) := by
  have he := (abs_lt.mp (h.2 (.inr true))).2
  simp only [stat, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at he
  linarith

lemma Good.energy_bound {x : I → ℝ} (h : d.Good e x) (j : J) :
    |energy (d.vector x j) - Fintype.card I * d.w j| < Fintype.card I * e := by
  have he := h.2 (.inl j)
  simp only [stat, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at he
  exact he

omit [Fintype J] in
lemma remainder_apply (x : W → I → ℝ) (v w : W) :
    d.remainder x v w = (Fintype.card I : ℝ)⁻¹ * ∑ i, d.residual (x v i) (x w i) := by
  simp [remainder, Matrix.sum_apply]

lemma Valid.psd_residual [Fintype W] (hd : d.Valid)
    {x : W → I → ℝ} (hx : ∀ v, d.Good e (x v)) :
    (d.remainder x).PosSemidef := by
  unfold remainder
  apply Matrix.PosSemidef.smul _ (by positivity)
  exact Matrix.posSemidef_sum _ fun i _ => hd.psd W (fun v => x v i) fun v => (hx v).1 i

lemma Good.diagonal {x : W → I → ℝ} {v : W} (h : d.Good e (x v))
    (hn : 0 < (Fintype.card I : ℝ)) :
    d.remainder x v v ≤ d.A + e := by
  rw [remainder_apply, inv_mul_le_iff₀ hn]
  refine le_trans (Finset.sum_le_sum ?_) h.total_bound
  intro i _
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma Valid.distance_sum (hd : d.Valid)
    {x y : I → ℝ} (hx : d.Good e x) (hy : d.Good e y) :
    taxi x y = (∑ i, d.total (x i)) + (∑ i, d.total (y i)) -
      2 * ((∑ i, d.residual (x i) (y i)) +
        ∑ j, ∑ i, d.vector x j i * d.vector y j i) := by
  unfold taxi vector
  have he (i : I) := hd.distance (x i) (y i) (hx.1 i) (hy.1 i)
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm]

lemma Good.cosine_bound {x y : I → ℝ} (hx : d.Good e x) (hy : d.Good e y)
    (hn : 0 < (Fintype.card I : ℝ)) (he : 0 < e) (hw : ∀ j, e < d.w j) :
    (Fintype.card I : ℝ) *
      (∑ j, d.w j * cosine (d.vector x j) (d.vector y j)) ≤
      (∑ j, ∑ i, d.vector x j i * d.vector y j i)
        + Fintype.card J * ((Fintype.card I : ℝ) * e) := by
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ j, ((∑ i, d.vector x j i * d.vector y j i) +
      (Fintype.card I : ℝ) * e))
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact normalized_dot (mul_pos hn he) (mul_lt_mul_of_pos_left (hw j) hn)
      (hx.energy_bound j) (hy.energy_bound j)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

lemma Valid.offdiag (hd : d.Valid)
    {x : W → I → ℝ} {v w : W} (hx : d.Good e (x v)) (hy : d.Good e (x w))
    (hn : 0 < (Fintype.card I : ℝ)) (he : 0 < e) (hw : ∀ j, e < d.w j)
    (hdist : (Fintype.card I : ℝ) ≤ taxi (x v) (x w)) (ρ : J → ℝ)
    {ε : ℝ} (hs : ε + ((Fintype.card J : ℝ) + 1) * e ≤ (1 - d.cost ρ) / 2) :
    ε + d.remainder x v w +
      ∑ j, d.w j * (cosine (d.vector (x v) j) (d.vector (x w) j) - ρ j) ≤ 0 := by
  rw [hd.distance_sum hx hy] at hdist
  have hcos := hx.cosine_bound hy hn he hw
  unfold cost at hs
  rw [remainder_apply]
  simp only [mul_sub, Finset.sum_sub_distrib]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, mul_add, mul_inv_cancel_left₀ hn.ne', mul_zero]
  linarith [hx.total_bound, hy.total_bound, mul_le_mul_of_nonneg_left hs hn.le]

lemma Good.energy_pos {x : I → ℝ} (hx : d.Good e x)
    (hn : 0 < (Fintype.card I : ℝ)) (hw : ∀ j, e < d.w j) (j : J) :
    0 < energy (d.vector x j) := by
  linarith [(abs_lt.mp (hx.energy_bound j)).1, mul_lt_mul_of_pos_left (hw j) hn]

theorem Valid.typical {ρ : J → ℝ} {R : ℝ} (hd : d.Valid)
    (hb : BlockBound d.Y ρ R) (hg : d.cost ρ < 1) :
    TypicalInput d.density d.stat R := by
  intro δ hδ
  let ε := (1 - d.cost ρ) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let k := (Fintype.card J : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  have hw : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j, e < d.w j := by
    refine eventually_all.mpr fun j => ?_
    exact (gt_mem_nhds (hd.positive j)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ e : ℝ in 𝓝[>] 0, e < ε / k :=
    (gt_mem_nhds (div_pos hε hk)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, hew, hes⟩ := (hp.and (hw.and hs)).exists
  have hsep : ε + ((Fintype.card J : ℝ) + 1) * e ≤ (1 - d.cost ρ) / 2 := by
    have h := (lt_div_iff₀ hk).mp hes
    dsimp [ε, k] at *
    linarith
  refine ⟨e, he, ?_⟩
  filter_upwards [hb d.w hd.positive ε (d.A + e) δ hε (by linarith [hd.nonneg]) hδ,
    eventually_gt_atTop 0] with n hc hn
  intro I _ _ hI W _ x hxs hdist
  subst n
  have hn' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn
  have hx (v : W) : d.Good e (x v) := hxs v
  exact hc I W rfl (fun v i => d.code (x v i)) (d.remainder x)
    (fun j v => (hx v).energy_pos hn' hew j) (hd.psd_residual hx)
    (fun v => (hx v).diagonal hn')
    (fun v w hv => hd.offdiag (hx v) (hx w) hn' he hew (hdist v w hv) ρ hsep)

theorem Valid.entropy {ρ : J → ℝ} {R : ℝ} (hd : d.Valid)
    (hb : BlockBound d.Y ρ R) (hg : d.cost ρ < 1) :
    EntropyInput d.H R :=
  (hd.typical hb hg).entropy hd.density hd.centered (.inr false) (fun _ _ => rfl)

end Chart

end BrightABC
