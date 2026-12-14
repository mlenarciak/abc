import ABCHeight.Descent.Cut

/-!
# Preservation of all polynomial hypotheses under Hasse extraction
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

def wt (d : ℕ →₀ ℕ) : ℝ := Finsupp.weight (fun i : ℕ => ((2+i:ℕ):ℝ)) d

lemma wt_add (d e : ℕ →₀ ℕ) : wt (d+e) = wt d + wt e := map_add _ _ _

lemma wt_neg (d : ℕ →₀ ℕ) :
    Finsupp.weight (fun i : ℕ => -((2+i:ℕ):ℝ)) d = -wt d := by
  simp only [wt,Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,mul_neg,Finset.sum_neg_distrib]

variable {F : Type*} [Field F] {s : Finset F} {D : F → ℝ} {r : ℕ}
    {L : ℝ} {P : ZP ℕ F}

lemma Admissible.cut' (h : Admissible s D r L P) {β : ℕ →₀ ℕ} (hn : cut β P ≠ 0) :
    Admissible s D r (L - wt β) (cut β P) := by
  refine ⟨hn,?_,h.ceiling.cut' β,h.strong.cut' hn,h.range.cut' β,
    fun c hc => (h.tags _ hc).cut' hn⟩
  have he := h.energy.cut' β
  rw [wt_neg] at he
  exact he.mono (by linarith)

lemma Admissible.monomial (h : Admissible s D r L P) {d : ℕ →₀ ℕ} {l : ℕ}
    (hd : ((pack P).coeff d).coeff l ≠ 0) :
    L = l + wt d := by
  have he := cap_iff_coeff.mp h.energy d l hd
  have hc := cap_iff_coeff.mp h.ceiling d l hd
  rw [wt_neg] at he
  change l*1 + wt d ≤ L at hc
  linarith

lemma Admissible.ordinary_slice (h : Admissible s D r L P) (hz : 0 ∈ s)
    {d : ℕ →₀ ℕ} (hd : d ∈ (pack P).support) :
    wt d ≤ L ∧ (mass P:ℝ) ≤ D 0 / 4 + d.degree := by
  let l := ((pack P).coeff d).natDegree
  have hn : ((pack P).coeff d).coeff l ≠ 0 :=
    leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
  have he := h.monomial hn
  have hg : 2*(mass P-d.degree) ≤ l :=
    le_of_not_gt (fun hl => hn (X_pow_dvd_iff.mp (h.strong d) l hl))
  have hg' : 2*(mass P:ℝ) ≤ l+2*d.degree := by
    exact_mod_cast (show 2*mass P ≤ l+2*d.degree by omega)
  have ht := h.tags 0 hz
  rw [translate_zero] at ht
  have hu := ht d l (by rw [MvPolynomial.mem_support_iff,← pack_coeff]; exact hn)
  constructor <;> linarith only [he,hg',hu,Nat.cast_nonneg (α:=ℝ) l]

lemma Admissible.reset_rank (h : Admissible s D r L P)
    {i : ℕ} (hx : InRange (2+·) ((i:ℝ)+2) P) :
    Admissible s D i L P :=
  ⟨h.nonzero,h.energy,h.ceiling,h.strong,hx,h.tags⟩

end ABCHeight.Descent.Tangent
