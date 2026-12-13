module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The additional variables describe multiplicative units whose errors
   are measured jointly in the Witt grading. -/
public import OAI.NumberTheory.ABC.Residual.Formal
public import OAI.NumberTheory.ABC.Residual.Budget
public import OAI.NumberTheory.ABC.Residual.Substitute
public import OAI.NumberTheory.ABC.Residual.Extract
import all OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import OAI.NumberTheory.ABC.Witt.Eval
import OAI.NumberTheory.ABC.Witt.Bounds

@[expose] public section
noncomputable section

namespace ABCHeight.Units
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Count OAI.NumberTheory.ABC.Vanishing

inductive Var (ι : Type)
  | factor (i : ι)
  | other
  | scale
  | err (j : Fin 2)

variable {s : ℕ} {ι R : Type}

namespace Var

def assign (g : ι → R) (y z : R) (δ : Fin 2 → R) : Var ι → R
  | .factor i => g i
  | .other => y
  | .scale => z
  | .err j => δ j

def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)
end Var

def errWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 0 0 (fun _ => 1))

variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]

def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) * (wx .scale + wx (.err 0)),
      wx .other * (wx .scale + wx (.err 1))] f

def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (errWt p) m ≤ r) (formal p e f)

def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b

variable {p}

theorem high_formal_sub_kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) :
    High (errWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)

theorem waeval_formal {A : Type} [CommRing A] [Algebra R A]
    (e : ι → ℕ) (f : WP (Fin 2) s R) (g : ι → W p s A) (y z : W p s A)
    (δ : Fin 2 → W p s A) :
    waeval (Var.assign g y z δ) (formal p e f) =
      waeval ![(∏ i, g i ^ e i) * (z + δ 0), y * (z + δ 1)] f := by
  rw [formal, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign], by simp [Var.assign]⟩

/-- Only the two unit errors are truncated. The first coordinate retains
    the product of all powers in every term, with no additive displacement. -/
theorem jet_substitute [NeZero s] {σ : Type}
    {e b : ι → ℕ} {f : WP (Fin 2) s R} {r : ℝ}
    (hextract : (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f)
    {t : σ → W p s R}
    (g : ι → W p s (WP σ s R)) (y z : W p s (WP σ s R))
    (δ : Fin 2 → W p s (WP σ s R))
    (hδ : ∀ i, WLow (wt p) 1 (W.map (shift t) (δ i))) :
    Jet t r (waeval ![(∏ i, g i ^ e i) * (z + δ 0), y * (z + δ 1)] f)
      ((∏ i, W.base (g i) ^ b i) *
       waeval (Var.assign g y z δ) (residual p r e b f)) := by
  have eq : (∏ i, W.base (g i) ^ b i) *
      waeval (Var.assign g y z δ) (residual p r e b f) =
      waeval (Var.assign g y z δ) (kept p r e f) := by
    simp [← hextract, Var.base, Var.assign, W.base_apply]
  rw [eq, ← waeval_formal, Jet, ← map_sub, algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i : σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v,j⟩
  cases v with
  | err i => exact hδ i j
  | _ => simp [errWt, scaledWt, Var.assign]; exact Low.any hw

variable [CharP R p] [NeZero s]

/-- Every factor keeps its full base-power divisibility, before any cut. -/
private theorem low_factor [DecidableEq (Var ι)]
    (e : ι → ℕ) {f : WP (Fin 2) s R}
    (i : ι) (he : 0 < e i) (hp : e i < p)
    {d : ℝ} (hf : Low xBase d (powX p (e i) f)) :
    Low (Pi.single (Var.base i) 1) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc]
  apply Stability.on_product (Nat.not_dvd_of_pos_of_lt he hp) hf _
  · exact Low.X (by simp [Var.base])
  · intro j
    rw [Pi.single_apply]
    split <;> simp

theorem extract
    {e : ι → ℕ} (he : ∀ i, 0 < e i) (hp : ∀ i, e i < p)
    {f : WP (Fin 2) s R} {ord : ι → ℝ}
    (hf : ∀ i, Low xBase (ord i) (powX p (e i) f))
    {r : ℝ} {b : ι → ℕ}
    (hb : ∀ i, (b i : ℝ) ≤ max 0 (ord i)) :
    (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh, _⟩ := mem_support_keep.mp hm
  have hm' := low_factor e i (he i) (hp i) (hf i) m mh
  dsimp only at hm'
  rw [Finsupp.weight_single_index, nsmul_eq_mul, mul_one] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  exact (hb i).trans (max_le (by positivity) hm')

end ABCHeight.Units
