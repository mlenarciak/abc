import BrightHarmonicWindow
import BrightSphereRate

/-!
# The polynomial degree input for the spherical code argument

For any positive a strictly above the Jacobi threshold, a polynomial
of degree at most a*n suffices in all sufficiently large dimensions.
The polynomial works simultaneously for every finite code.
-/

noncomputable section
open Real MeasureTheory Filter Topology
open BrightABC.Sphere

namespace BrightABC.Harmonic

open Polynomial

def limiting (x : ℝ) : ℝ := x * (1+x) / (1 + 2*x)^2

lemma parameters {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : r ^ 2 * (1 + 2 * a) ^ 2 < 4 * a * (1 + a)) :
    ∃ (x b : ℝ) (L : ℕ), 0 < x ∧ x < a ∧ 0 < b ∧ r < 2 * b ∧
      b ^ 2 < limiting x ∧ 0 < L ∧ 2 * b ≤ (2 * b - r) * L := by
  have hh : (r / 2) ^ 2 < limiting a := by
    unfold limiting
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hc : ContinuousAt limiting a := by unfold limiting; fun_prop (disch := positivity)
  have he : ∀ᶠ x in 𝓝[<] a, (r / 2) ^ 2 < limiting x :=
    (hc.tendsto.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ x in 𝓝[<] a, 0 < x :=
    (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ x in 𝓝[<] a, x < a := self_mem_nhdsWithin
  obtain ⟨x, hx, hxa, h⟩ := (hp.and (hl.and he)).exists
  obtain ⟨b, hb, hb'⟩ := exists_between ((lt_sqrt (by positivity : 0 ≤ r / 2)).mpr h)
  have hpos : 0 < b := by linarith
  have hdiff : 0 < 2 * b - r := by linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * b / (2 * b - r))
  have hl' : 0 < (L : ℝ) := lt_trans (by positivity) hL
  refine ⟨x, b, L, hx, hxa, hpos, by linarith, (lt_sqrt hpos.le).mp hb',
    by exact_mod_cast hl', ?_⟩
  linarith [(div_lt_iff₀ hdiff).mp hL]

lemma offset_limit {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Tendsto (fun n : ℕ => beta n (⌊x * n⌋₊ + j)) atTop (𝓝 (limiting x)) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  let k := fun n : ℕ => ⌊x * n⌋₊ + j
  have hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 x) := by
    simpa only [k, Nat.cast_add, add_div, add_zero, Function.comp_def] using
      ((tendsto_nat_floor_mul_div_atTop hx.le).comp ht).add (ht.const_div_atTop (j : ℝ))
  have hu : Tendsto (fun n : ℕ => (1 + (k n : ℝ) / n) - 3 / n) atTop (𝓝 (1 + x)) := by
    simpa only [sub_zero] using ((hk.const_add 1).sub (ht.const_div_atTop 3))
  have hv (a : ℝ) : Tendsto (fun n : ℕ => (1 + 2 * ((k n : ℝ) / n)) - a / n)
      atTop (𝓝 (1 + 2*x)) := by
    simpa only [sub_zero] using (((hk.const_mul 2).const_add 1).sub (ht.const_div_atTop a))
  have hh := (hk.mul hu).div ((hv 2).mul (hv 4))
    (by positivity : (1 + 2*x) * (1 + 2*x) ≠ 0)
  rw [limiting, sq]
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change _ = beta n (k n)
  unfold beta width
  conv_rhs => rw [← div_div_div_cancel_right₀ (by positivity : (n : ℝ)^2 ≠ 0)]
  simp only [Pi.div_apply]
  congr 1 <;> field_simp
  ring

theorem kl {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : r ^ 2 * (1 + 2 * a) ^ 2 < 4 * a * (1 + a)) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Polynomial ℝ,
      (P.natDegree : ℝ) ≤ a * n ∧ P.eval 1 = 1 ∧
      ∀ (I W : Type) [Fintype I] [Fintype W], Fintype.card I = n →
        ∀ u : W → I → ℝ, (∀ x, 0 < energy (u x)) →
          let t := fun x y => cosine (u x) (u y)
          (Matrix.of fun x y => P.eval (t x y)).PosSemidef ∧
          (Matrix.of fun x y => (t x y - r) * P.eval (t x y)).PosSemidef := by
  obtain ⟨x, b, L, hx, hxa, hb, hr', hβ, hL, hgap⟩ := parameters ha hr hs
  have he : ∀ᶠ n : ℕ in atTop, ∀ j : Fin L, b ^ 2 ≤ beta n (⌊x * n⌋₊ + (j.val+2)) := by
    refine eventually_all.mpr fun j => ?_
    exact ((offset_limit hx (j.val+2)).eventually (lt_mem_nhds hβ)).mono fun _ h => h.le
  filter_upwards [he, eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (L / (a - x)))] with n hβ' hn hd
  let k := ⌊x * n⌋₊
  let Q := window n k L b
  let c := (Q.eval 1)⁻¹
  have hQ : 0 < Q.eval 1 := window_positive hn k hL hb
  have hc : 0 < c := inv_pos.mpr hQ
  refine ⟨C c * Q, ?_, ?_, ?_⟩
  · have hh : (C c * Q).natDegree ≤ k + L :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact window_degree _ _ _ _)
    apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hh)
    push_cast
    have hk : (k : ℝ) ≤ x * n := Nat.floor_le (by positivity)
    linarith [(div_le_iff₀ (sub_pos.mpr hxa)).mp hd]
  · rw [eval_mul, eval_C]
    exact inv_mul_cancel₀ hQ.ne'
  intro I W _ _ hI u hu
  let v := fun x => unitVec (u x)
  have hv (x : W) : dot (v x) (v x) = 1 := unit_unit (hu x)
  have hβ'' (j : ℕ) (hj : j < L) : b ^ 2 ≤ beta n (k+j+2) := by
    simpa only [k, Nat.add_assoc] using hβ' ⟨j, hj⟩
  have hw := window_psd hn hI v hv hb hr' hgap hβ''
  constructor
  · refine (hw.1.scale hc.le).congr ?_
    intro x y
    rw [eval_mul, eval_C, show dot (v x) (v y) = cosine (u x) (u y) from dot_unit (hu x)]
  · refine (hw.2.scale hc.le).congr ?_
    intro x y
    rw [eval_mul, eval_C, show dot (v x) (v y) = cosine (u x) (u y) from dot_unit (hu x)]
    unfold Q
    ring

end BrightABC.Harmonic
