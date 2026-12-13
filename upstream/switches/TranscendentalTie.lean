import RationalTies
import HilbertSeventh

/-!
The algebraic nature of a tie is independent of the existence of
winners. We combine the valuation identity with Gelfond--Schneider.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

lemma tie_irrational {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    {t u : RawTriple} (ht : Admissible t) (hu : Admissible u)
    (diff : supportSize t ≠ supportSize u) (eq : ratio δ t = ratio δ u)
    (i j : ℤ) : (1 + δ : ℝ) ≠ (i:ℝ) / j := by
  intro hij
  have hj : j ≠ 0 := by
    rintro rfl
    simp at hij
    linarith
  have ep : δ = ((i-j).natAbs:ℝ) / j.natAbs := by
    have e : δ = ((i:ℝ)-j)/j := by
      rw [sub_div,div_self (by exact_mod_cast hj)]
      linarith
    rw [Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,Int.cast_sub,← abs_div,← e,abs_of_pos hd]
  have hq : 0 < j.natAbs := Int.natAbs_pos.mpr hj
  have hp : (i-j).natAbs < j.natAbs := by
    rw [ep] at hd'
    exact_mod_cast (div_lt_one (by positivity)).mp hd'
  have hp' : 0 < (i-j).natAbs := by
    rw [ep] at hd
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hd
    simp at hd
  rw [ep] at eq
  have nd : ¬ j.natAbs ∣ (i-j).natAbs := fun h => hp.not_ge (Nat.le_of_dvd hp' h)
  exact diff (unique_support hq nd ht hu eq).1


private lemma quotient_algebraic (a b : ℕ) :
    IsAlgebraic ℚ ((((a:ℝ)/b):ℝ):ℂ) := by
  simpa using (isAlgebraic_ratCast ℚ ((a:ℚ)/b) (A:=ℂ))

theorem transcendental_tie {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    {t u : RawTriple} (ht : Admissible t) (hu : Admissible u)
    (diff : supportSize t ≠ supportSize u) (eq : ratio δ t = ratio δ u) :
    Transcendental ℚ δ := by
  intro halg
  have bt : IsAlgebraic ℚ ((1+δ:ℝ):ℂ) := by
    exact IsAlgebraic.algebraMap (A:=ℂ) (IsAlgebraic.add isAlgebraic_one halg)
  have ht₀ : (0:ℝ) < supportSize t := by exact_mod_cast support_pos t
  have hu₀ : (0:ℝ) < supportSize u := by exact_mod_cast support_pos u
  have hu₁ : (0:ℝ) < u.2.2 := by exact_mod_cast height_pos hu
  have h₀ : ((supportSize t:ℝ)/supportSize u : ℝ) ≠ 0 := by positivity
  have h₁ : ((supportSize t:ℝ)/supportSize u : ℝ) ≠ 1 := by
    intro he
    exact diff (by exact_mod_cast (div_eq_one_iff_eq hu₀.ne').mp he)
  have trans := Setup.gelfondSchneider _ _
    (quotient_algebraic (supportSize t) (supportSize u)) bt
    ⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩ (by
      intro i j he
      apply tie_irrational hd hd' ht hu diff eq i j
      apply Complex.ofReal_injective
      push_cast at he ⊢
      exact he)
  have he : ((supportSize t:ℝ)/supportSize u)^(1+δ) = (t.2.2:ℝ)/u.2.2 := by
    change (t.2.2:ℝ)/(supportSize t:ℝ)^(1+δ) =
      (u.2.2:ℝ)/(supportSize u:ℝ)^(1+δ) at eq
    rw [Real.div_rpow ht₀.le hu₀.le]
    apply (div_eq_div_iff (by positivity) hu₁.ne').mpr
    rw [mul_comm _ (u.2.2:ℝ)]
    exact ((div_eq_div_iff (by positivity) (by positivity)).mp eq).symm
  rw [← Complex.ofReal_cpow (div_nonneg ht₀.le hu₀.le),he] at trans
  exact trans (quotient_algebraic _ _)

#print axioms transcendental_tie

end ABCHeight.Direct
