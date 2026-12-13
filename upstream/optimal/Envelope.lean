import RationalTies
import Surplus

/-!
A finite family of logarithmic affine functions works for all larger
increments at once. The endpoint can even be moved a short distance
to the left. Also record the exact monotonicity of winning records.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real TwoNorms.Benchmark

theorem admissible_mono {δ ε : ℝ} (hle : δ ≤ ε)
    {j : ℕ} (hj : Adequate δ j) : Adequate ε j := by
  refine ⟨hj.1, ?_⟩
  have hj' : (38:ℝ) ≤ j := by exact_mod_cast hj.1
  have hid : 0 ≤ (346573*(j:ℝ)-1235716) * (ε-δ) :=
    mul_nonneg (by linarith only [hj']) (by linarith only [hle])
  linarith only [hj.2,hid]

theorem one_list {δ ε : ℝ} (hd : 0 < δ) (hle : δ ≤ ε) {t : RawTriple} :
    globalBest ε t ↔ t ∈ candidates (3^tower (smallest δ)) ∧
      ∀ u ∈ candidates (3^tower (smallest δ)), ratio ε u ≤ ratio ε t :=
  global_iff_local (hd.trans_le hle) (admissible_mono hle (minimal hd))

theorem log_affine (δ : ℝ) {t : RawTriple} (ht : Admissible t) :
    log (ratio δ t) = log t.2.2 - (1+δ)*log (supportSize t) :=
  ratio_log δ (a:=t.1) (b:=t.2.1) (height_pos ht)

theorem score_test {δ : ℝ} {t u : RawTriple} (ht : Admissible t) (hu : Admissible u) :
    ratio δ t ≤ ratio δ u ↔
      log t.2.2 - log u.2.2 ≤ (1+δ) * (log (supportSize t) - log (supportSize u)) := by
  rw [← Real.log_le_log_iff (ratio_pos δ ht) (ratio_pos δ hu),
    log_affine δ ht,log_affine δ hu]
  constructor <;> intro h <;> linarith

theorem best_between {δ ε θ : ℝ} (h₁ : δ ≤ ε) (h₂ : ε ≤ θ)
    {t : RawTriple} (ht : globalBest δ t) (hu : globalBest θ t) :
    globalBest ε t := by
  refine ⟨ht.1,fun v hv => (score_test hv ht.1).mpr ?_⟩
  rcases le_total (log (supportSize t)) (log (supportSize v)) with h|h
  · exact ((score_test hv ht.1).mp (ht.2 v hv)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h))
  · exact ((score_test hv ht.1).mp (hu.2 v hv)).trans
      (mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.mpr h))

theorem record_order {δ ε : ℝ} (hd : 0 < δ) (hle : δ < ε)
    {t u : RawTriple} (ht : globalBest δ t) (hu : globalBest ε u) :
    (supportSize u = supportSize t ∧ u.2.2 = t.2.2) ∨
    (supportSize u < supportSize t ∧ u.2.2 < t.2.2) := by
  have h₀ := (score_test hu.1 ht.1).mp (ht.2 u hu.1)
  have h₁ := (score_test ht.1 hu.1).mp (hu.2 t ht.1)
  have pt := support_pos t
  have pu := support_pos u
  have pt' := height_pos ht.1
  have pu' := height_pos hu.1
  have hr : log (supportSize u) ≤ log (supportSize t) := by
    by_contra! h
    linarith only [h₀,h₁,mul_pos (sub_pos.mpr hle) (sub_pos.mpr h)]
  rcases hr.eq_or_lt with he|hl
  · rw [he] at h₀ h₁
    have hc : log u.2.2 = log t.2.2 := by linarith only [h₀,h₁]
    left
    constructor
    · exact_mod_cast Real.log_injOn_pos (by exact_mod_cast pu : (0:ℝ) < supportSize u)
        (by exact_mod_cast pt : (0:ℝ) < supportSize t) he
    · exact_mod_cast Real.log_injOn_pos (by exact_mod_cast pu' : (0:ℝ) < u.2.2)
        (by exact_mod_cast pt' : (0:ℝ) < t.2.2) hc
  · have hc : log u.2.2 < log t.2.2 := by
      exact sub_neg.mp (h₀.trans_lt
        (mul_neg_of_pos_of_neg (by linarith only [hd]) (sub_neg.mpr hl)))
    right
    constructor
    · exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hl
    · exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hc

#print axioms one_list
#print axioms best_between
#print axioms record_order

end ABCHeight.Direct
