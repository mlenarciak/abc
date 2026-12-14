import ABCHeight.Descent.CutData
import Mathlib.Data.Finsupp.Lex

/-!
# Lexicographically maximal tails by disjoint Hasse extraction
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

def lower (h : ℝ) (d : ℕ →₀ ℕ) := d.filter (fun j => ((2+j:ℕ):ℝ) ≤ h)
def upper (h : ℝ) (d : ℕ →₀ ℕ) := d.filter (fun j => ¬((2+j:ℕ):ℝ) ≤ h)

lemma lower_upper (h : ℝ) (d : ℕ →₀ ℕ) :
    lower h d + upper h d = d := Finsupp.filter_add_filter_not d _

lemma separate_split (h : ℝ) (d : ℕ →₀ ℕ) : Separate (lower h d) (upper h d) := by
  intro i
  simp only [lower,upper,Finsupp.filter_apply]
  by_cases hh : ((2+i:ℕ):ℝ) ≤ h
  · right; rw [ite_eq_right (not_not.mpr hh)]
  left; rw [ite_eq_right hh]

lemma separate_rev (h : ℝ) (d : ℕ →₀ ℕ) : Separate (upper h d) (lower h d) :=
  fun i => (separate_split h d i).symm

variable {F : Type*} [Field F] {s : Finset F} {D : F → ℝ} {r : ℕ}
    {L : ℝ} {P : ZP ℕ F}

structure Leading (P : ZP ℕ F) (e : ℕ →₀ ℕ) : Prop where
  mem : e ∈ (pack P).support
  top : ∀ d ∈ (pack P).support, toColex d ≤ toColex e

theorem leading_exists (hn : P ≠ 0) : ∃ e, Leading P e := by
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image (pack P).support toColex
    (MvPolynomial.support_nonempty.mpr (pack_ne hn))
  exact ⟨e,he,hmax⟩

lemma tail_range {e : ℕ →₀ ℕ} (ht : Leading P e) (i : ℕ) :
    InRange (2+·) ((i:ℝ)+2) (cut (upper i e) P) := by
  rw [range_packed,pack_cut]
  intro d hd j hj
  by_contra hv
  have hc := ht.top _ (hasse_origin hd)
  let m := d.support.max' ⟨j,hj⟩
  have hm : j ≤ m := Finset.le_max' _ _ hj
  have hz : d m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have he (k : ℕ) (hk : m ≤ k) : upper i e k = e k := by
    have hu : ¬((2+k:ℕ):ℝ) ≤ i := by exact_mod_cast (show ¬2+k ≤ i by omega)
    exact Finsupp.filter_apply_pos _ _ hu
  apply not_lt_of_ge hc
  rw [Finsupp.Colex.lt_iff]
  refine ⟨m,?_,?_⟩
  · intro k hk
    have hk0 : d k = 0 := Finsupp.notMem_support_iff.mp fun hk' =>
      Nat.not_le.mpr hk (Finset.le_max' _ _ hk')
    rw [ofColex_toColex,ofColex_toColex,Finsupp.add_apply,hk0,zero_add,he k hk.le]
  rw [ofColex_toColex,ofColex_toColex,Finsupp.add_apply,he m le_rfl]
  omega

lemma Admissible.prefix (ha : Admissible s D r L P) {e : ℕ →₀ ℕ}
    (ht : Leading P e) (i : ℕ) :
    Admissible s D i (L - wt (upper i e)) (cut (upper i e) P) := by
  have hn := cut_nonzero (P:=P) (separate_split i e) (by rw [lower_upper]; exact ht.mem)
  exact (ha.cut' hn).reset_rank (tail_range ht i)

theorem Admissible.derivative (ha : Admissible s D r L P) (hz : 0 ∈ s)
    {e : ℕ →₀ ℕ} (he : e ∈ (pack P).support) (h : ℝ) :
    Admissible s D r (L - wt (lower h e)) (cut (lower h e) P) ∧
    (mass (cut (lower h e) P):ℝ) ≤ D 0 / 4 + (upper h e).degree := by
  have hn := cut_nonzero (P:=P) (separate_rev h e) (by rw [add_comm,lower_upper]; exact he)
  have hl := cut_mass hn
  have hd : (lower h e).degree + (upper h e).degree = e.degree := by rw [← map_add,lower_upper]
  have hu : (mass (cut (lower h e) P):ℝ)+e.degree ≤ (mass P:ℝ)+(upper h e).degree := by
    exact_mod_cast (show mass (cut (lower h e) P)+e.degree ≤ mass P+(upper h e).degree by omega)
  exact ⟨ha.cut' hn,by linarith only [hu,(ha.ordinary_slice hz he).2]⟩

end ABCHeight.Descent.Tangent
