import ABCHeight.Descent.Amplitude
import Mathlib.Data.Finsupp.Weight
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Signed filtrations for multivariate substitution
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial Finsupp

variable {F σ τ ι : Type*} [CommRing F] [Nontrivial F]

def charge (a : ℝ) (w : σ → ℝ) : Option σ → ℝ
  | none => a
  | Option.some i => w i

theorem weight_option (a : ℝ) (w : σ → ℝ) (j : ℕ) (d : σ →₀ ℕ) :
    weight (charge a w) (d.optionElim j) = j * a + weight w d := by
  rw [weight_apply, sum_option_index _ _ (by simp) (by simp [add_smul]),weight_apply]
  simp [charge,nsmul_eq_mul]

def Cap (w : σ → ℝ) (D : ℝ) (P : MP σ F) : Prop :=
  ∀ d ∈ P.support, weight w d ≤ D

namespace Cap

variable {w : σ → ℝ} {D E : ℝ} {P Q : MP σ F}

omit [Nontrivial F] in
lemma mono (h : Cap w D P) (hde : D ≤ E) : Cap w E P :=
  fun d hd => (h d hd).trans hde

omit [Nontrivial F] in
lemma zero (w : σ → ℝ) (D : ℝ) : Cap w D (0 : MP σ F) := by
  simp [Cap]

omit [Nontrivial F] in
lemma const (w : σ → ℝ) (a : F) : Cap w 0 (C a) := by
  classical
  by_cases ha : a = 0 <;> simp [Cap,support_C,ha]

lemma var (w : σ → ℝ) (i : σ) : Cap w (w i) (X i : MP σ F) := by
  simp [Cap,support_X,weight_single]

omit [Nontrivial F] in
lemma add (hp : Cap w D P) (hq : Cap w D Q) : Cap w D (P + Q) := by
  classical
  intro d hd
  exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hp d) (hq d)

omit [Nontrivial F] in
lemma mul (hp : Cap w D P) (hq : Cap w E Q) : Cap w (D+E) (P * Q) := by
  classical
  intro d hd
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact add_le_add (hp _ hi) (hq _ hj)

omit [Nontrivial F] in
lemma const_mul (hp : Cap w D P) (a : F) : Cap w D (C a * P) := by
  simpa only [zero_add] using (const w a).mul hp

omit [Nontrivial F] in
lemma pow (hp : Cap w D P) (n : ℕ) : Cap w (n • D) (P ^ n) := by
  induction n with
  | zero => simpa only [map_one,pow_zero,zero_smul] using (const (F:=F) w 1)
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact ih.mul hp

omit [Nontrivial F] in
lemma prod (s : Finset ι) (V : ι → ℝ) (f : ι → MP σ F)
    (h : ∀ i ∈ s, Cap w (V i) (f i)) : Cap w (∑ i ∈ s, V i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [map_one,Finset.prod_empty,Finset.sum_empty] using (const (F:=F) w 1)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

omit [Nontrivial F] in
lemma subst_on (h : Cap w D P) {v : τ → ℝ} (f : σ → MP τ F)
    (hf : ∀ d ∈ P.support, ∀ i ∈ d.support, Cap v (w i) (f i)) : Cap v D (eval₂Hom C f P) := by
  classical
  intro d hd
  rw [P.as_sum,map_sum] at hd
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [eval₂Hom_monomial] at he
  have hh : Cap v (weight w i) (i.prod fun j n => f j ^ n) := by
    rw [weight_apply]
    exact prod i.support _ _ (fun j hj => (hf i hi j hj).pow (i j))
  exact ((hh.const_mul _).mono (h _ hi)) _ he

omit [Nontrivial F] in
lemma subst (h : Cap w D P) {v : τ → ℝ} (f : σ → MP τ F)
    (hf : ∀ i, Cap v (w i) (f i)) : Cap v D (eval₂Hom C f P) :=
  h.subst_on f fun _ _ i _ => hf i

omit [Nontrivial F] in
lemma slice {a : ℝ} {Q : MP (Option σ) F} (h : Cap (charge a w) D Q) (j : ℕ) :
    Cap w (D - j*a) ((optionEquivLeft F σ Q).coeff j) := by
  intro d hd
  have hh := h _ ((mem_support_coeff_optionEquivLeft F).mp hd)
  rw [weight_option] at hh
  exact le_sub_iff_add_le'.mpr hh

end Cap
end ABCHeight.Descent.Tangent
