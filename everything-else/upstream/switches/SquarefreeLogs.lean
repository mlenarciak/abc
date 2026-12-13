import Switches

/-!
Squarefree supports and four exponentials.
The first statement of the four exponentials theorem is a named
hypothesis. This allows auditing the arithmetic reduction separately.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real

def Four : Prop :=
  ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j))

noncomputable def logDiff (u t : RawTriple) := log (supportSize u) - log (supportSize t)

private lemma non_collinear {u t v : RawTriple} (h : supportSize t ≠ supportSize u)
    {p q : ℕ} (hqp : q < p)
    (he : (q:ℝ) * logDiff v t = p * logDiff u t) : False := by
  have ht := support_pos t
  have hu := support_pos u
  have hv := support_pos v
  have e : supportSize v^q * supportSize t^p = supportSize u^p * supportSize t^q := by
    suffices ((supportSize v:ℝ)^q * (supportSize t:ℝ)^p =
        (supportSize u:ℝ)^p * (supportSize t:ℝ)^q) by exact_mod_cast this
    apply Real.log_injOn_pos
    · exact Set.mem_Ioi.mpr (by positivity)
    · exact Set.mem_Ioi.mpr (by positivity)
    dsimp [logDiff] at he
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
    linarith only [he]
  refine h (Nat.eq_of_factorization_eq ht.ne' hu.ne' (fun r => ?_))
  have hr := congrArg (fun x : ℕ => x.factorization r) e
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)] at hr
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hr
  have bit (x : RawTriple) : (supportSize x).factorization r = 0 ∨
      (supportSize x).factorization r = 1 := by have := support_exp x r; omega
  rcases bit t with t₀|t₀ <;> rcases bit u with u₀|u₀ <;> rcases bit v with v₀|v₀ <;>
    simp only [t₀,u₀,v₀,mul_zero,mul_one,add_zero] at hr ⊢ <;> omega

theorem three_logs_independent {t u v : RawTriple}
    (hi : supportSize t < supportSize u) (hj : supportSize u < supportSize v) :
    LinearIndependent ℚ ![(logDiff v t : ℂ),(logDiff u t : ℂ)] := by
  have ht : (0:ℝ) < supportSize t := by exact_mod_cast support_pos t
  have hu : (0:ℝ) < supportSize u := by exact_mod_cast support_pos u
  have ha : 0 < logDiff u t :=
    sub_pos.mpr (Real.log_lt_log ht (by exact_mod_cast hi))
  have hb : logDiff u t < logDiff v t := by
    exact sub_lt_sub_right (Real.log_lt_log hu (by exact_mod_cast hj)) _
  refine linearIndependent_fin2.mpr ⟨?_,?_⟩
  · change (logDiff u t : ℂ) ≠ 0
    exact_mod_cast ha.ne'
  intro a he
  change a • (logDiff u t : ℂ) = (logDiff v t : ℂ) at he
  have he' : (a:ℝ) * logDiff u t = logDiff v t := by
    apply Complex.ofReal_injective
    simpa [Rat.smul_def] using he
  have en : (a.den:ℝ) * logDiff v t = a.num * logDiff u t := by
    rw [Rat.cast_def] at he'
    rw [← he',← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast a.den_ne_zero)]
  have hd : 0 < a.den := a.den_pos
  have hn : (a.den:ℝ) < a.num := by
    exact lt_of_mul_lt_mul_right (by rw [← en]; gcongr) ha.le
  have hn' : (a.den:ℤ) < a.num := by exact_mod_cast hn
  have heq : (a.num.natAbs:ℤ) = a.num := by omega
  apply non_collinear (v:=v) hi.ne (show a.den < a.num.natAbs by omega)
  rw [← Int.cast_natCast a.num.natAbs, heq]
  exact en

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

theorem no_three (four : Four) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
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
    apply tie_irrational hd hd' ht hu hi.ne eq q.num q.den
    rw [← e,Rat.cast_def,Int.cast_natCast]
  obtain ⟨i,j,hij⟩ := four _ _ (three_logs_independent hi hj) hy
  fin_cases i
  · exact hij (two_algebraic ht hv eq' j)
  · exact hij (two_algebraic ht hu eq j)

#print axioms three_logs_independent
#print axioms no_three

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

theorem exactly_two (four : Four) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (h : isSwitch δ) :
    ∃ t u, globalBest δ t ∧ globalBest δ u ∧ supportSize t < supportSize u ∧
      ∀ v, globalBest δ v →
      (supportSize v,v.2.2) = (supportSize t,t.2.2) ∨
      (supportSize v,v.2.2) = (supportSize u,u.2.2) := by
  obtain ⟨t,u,ht,hu,hl⟩ :
      ∃ t u, globalBest δ t ∧ globalBest δ u ∧ supportSize t < supportSize u := by
    obtain ⟨x,y,hx,hy,hxy⟩ := h
    rcases hxy.lt_or_gt with he|he
    · exact ⟨x,y,hx,hy,he⟩
    · exact ⟨y,x,hy,hx,he⟩
  have eq {x y : RawTriple} (hx : globalBest δ x) (hy : globalBest δ y) :
      ratio δ x = ratio δ y := (hy.2 x hx.1).antisymm (hx.2 y hy.1)
  refine ⟨t,u,ht,hu,hl,fun v hv => ?_⟩
  rcases lt_trichotomy (supportSize v) (supportSize t) with h₁|h₁|h₁
  · exact (no_three four hd hd' hv.1 ht.1 hu.1 h₁ hl (eq hv ht) (eq hv hu)).elim
  · exact Or.inl (same_pair hv.1 ht.1 (eq hv ht) h₁)
  rcases lt_trichotomy (supportSize v) (supportSize u) with h₂|h₂|h₂
  · exact (no_three four hd hd' ht.1 hv.1 hu.1 h₁ h₂ (eq ht hv) (eq ht hu)).elim
  · exact Or.inr (same_pair hv.1 hu.1 (eq hv hu) h₂)
  · exact (no_three four hd hd' ht.1 hu.1 hv.1 hl h₂ (eq ht hu) (eq ht hv)).elim

#print axioms exactly_two

end ABCHeight.Direct
