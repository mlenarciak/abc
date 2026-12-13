import IntegerMultiplier

/-!
Arbitrary ties at every nonintegral exponent above one. The
squarefree valuation test places no upper bound on the exponent.
The two height-radical pairs need not be optimal.
-/
namespace ABCHeight.Direct.Ties
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real

lemma irrat {δ : ℝ} (hd : 0 < δ) (hn : ∀ n : ℕ, δ ≠ n)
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
  have nd : ¬ j.natAbs ∣ (i-j).natAbs := by
    rintro ⟨k, hk⟩
    apply hn k
    rw [ep, hk, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [ep] at eq
  exact diff (unique_support hq nd ht hu eq).1

private lemma quotient_algebraic (a b : ℕ) :
    IsAlgebraic ℚ ((((a:ℝ)/b):ℝ):ℂ) := by
  simpa using (isAlgebraic_ratCast ℚ ((a:ℚ)/b) (A:=ℂ))

theorem trans_delta {δ : ℝ} (hd : 0 < δ) (hn : ∀ n : ℕ, δ ≠ n)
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
      apply irrat hd hn ht hu diff eq i j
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


private theorem exp_quotient {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsAlgebraic ℚ (Complex.exp ((log a - log b : ℝ):ℂ)) := by
  rw [← Complex.ofReal_exp,Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by positivity)]
  simpa using (isAlgebraic_ratCast ℚ ((a:ℚ)/b) (A:=ℂ))

private theorem two_algebraic {δ : ℝ} {t u : RawTriple}
    (ht : Admissible t) (hu : Admissible u) (eq : ratio δ t = ratio δ u) :
    ∀ j : Fin 2, IsAlgebraic ℚ
      (Complex.exp ((logDiff u t : ℂ) * ![((1+δ:ℝ):ℂ),1] j)) := by
  have he := congrArg log eq
  rw [log_affine δ ht,log_affine δ hu] at he
  have hc : logDiff u t * (1+δ) = log u.2.2 - log t.2.2 := by
    dsimp [logDiff]
    linarith only [he]
  intro j
  fin_cases j
  · change IsAlgebraic ℚ (Complex.exp ((logDiff u t : ℂ) * ((1+δ:ℝ):ℂ)))
    rw [← Complex.ofReal_mul,hc]
    exact exp_quotient (height_pos hu) (height_pos ht)
  · change IsAlgebraic ℚ (Complex.exp ((logDiff u t : ℂ) * 1))
    rw [mul_one]
    exact exp_quotient (support_pos u) (support_pos t)

theorem not_three (four : Four) {δ : ℝ} (hd : 0 < δ) (hn : ∀ n : ℕ, δ ≠ n)
    {t u v : RawTriple} (ht : Admissible t) (hu : Admissible u) (hv : Admissible v)
    (hi : supportSize t < supportSize u) (hj : supportSize u < supportSize v)
    (eq : ratio δ t = ratio δ u) (eq' : ratio δ t = ratio δ v) : False := by
  have hy : LinearIndependent ℚ ![((1+δ:ℝ):ℂ),1] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero,?_⟩
    intro q hq
    change q • (1 : ℂ) = ((1+δ:ℝ):ℂ) at hq
    have e : (q:ℝ) = 1+δ := by
      apply Complex.ofReal_injective
      simpa [Rat.smul_def] using hq
    apply irrat hd hn ht hu hi.ne eq q.num q.den
    rw [← e,Rat.cast_def,Int.cast_natCast]
  obtain ⟨i,j,hij⟩ := four _ _ (three_logs_independent hi hj) hy
  fin_cases i
  · exact hij (two_algebraic ht hv eq' j)
  · exact hij (two_algebraic ht hu eq j)

private theorem same_pair {t u : RawTriple} {δ : ℝ} (ht : Admissible t)
    (hu : Admissible u) (eq : ratio δ t = ratio δ u) (he : supportSize t = supportSize u) :
    (supportSize t,t.2.2) = (supportSize u,u.2.2) := by
  have hl := congrArg log eq
  rw [log_affine δ ht,log_affine δ hu,he] at hl
  have hx := (sub_left_inj.mp hl)
  have hc : t.2.2 = u.2.2 := by
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr
      (show (0:ℝ) < t.2.2 by exact_mod_cast height_pos ht)) (Set.mem_Ioi.mpr
        (show (0:ℝ) < u.2.2 by exact_mod_cast height_pos hu)) hx
  rw [he,hc]

def pair (t : RawTriple) : ℕ × ℕ := (supportSize t,t.2.2)

private lemma only (four : Four) {δ : ℝ} (hd : 0 < δ) (hn : ∀ n : ℕ, δ ≠ n)
    {t u v : RawTriple} (ht : Admissible t) (hu : Admissible u) (hv : Admissible v)
    (hl : supportSize t < supportSize u)
    (e : ratio δ t = ratio δ u) (e' : ratio δ v = ratio δ t) :
    pair v = pair t ∨ pair v = pair u := by
  rcases lt_trichotomy (supportSize v) (supportSize t) with h₁|h₁|h₁
  · exact (not_three four hd hn hv ht hu h₁ hl e' (e'.trans e)).elim
  · exact Or.inl (same_pair hv ht e' h₁)
  rcases lt_trichotomy (supportSize v) (supportSize u) with h₂|h₂|h₂
  · exact (not_three four hd hn ht hv hu h₁ h₂ e'.symm e).elim
  · exact Or.inr (same_pair hv hu (e'.trans e) h₂)
  · exact (not_three four hd hn ht hu hv hl h₂ e e'.symm).elim

/-- A tie among distinct numerical pairs at any nonintegral exponent
above one has transcendental exponent and score. Only those two pairs
attain that score. -/
theorem classify (four : Four) {s : ℝ} (hs : 1 < s) (hn : ∀ n : ℕ, s ≠ n)
    {t u : RawTriple} (ht : Admissible t) (hu : Admissible u)
    (hdiff : pair t ≠ pair u) (e : ratio (s-1) t = ratio (s-1) u) :
    Transcendental ℚ s ∧ Transcendental ℚ (ratio (s-1) t) ∧
      ∀ v, Admissible v → ratio (s-1) v = ratio (s-1) t → pair v = pair t ∨ pair v = pair u := by
  have hd : 0 < s-1 := sub_pos.mpr hs
  have hn' : ∀ n : ℕ, s-1 ≠ n := by
    intro n h
    apply hn (n+1)
    rw [Nat.cast_add, Nat.cast_one, ← h, sub_add_cancel]
  have hP : supportSize t ≠ supportSize u :=
    fun h => hdiff (same_pair ht hu e h)
  have he : Transcendental ℚ s := fun ha =>
    trans_delta hd hn' ht hu hP e (ha.sub isAlgebraic_one)
  have hi : Irrational s := by
    rintro ⟨q,rfl⟩
    exact he (isAlgebraic_ratCast ℚ q)
  refine ⟨he, fun ha => hP (algebraic_pair four hi ht hu ha (e ▸ ha)), ?_⟩
  intro v hv h
  rcases hP.lt_or_gt with hl | hl
  · exact only four hd hn' ht hu hv hl e h
  · exact (only four hd hn' hu ht hv hl e.symm (h.trans e)).symm

#print axioms classify

end ABCHeight.Direct.Ties
