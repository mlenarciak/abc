import Quality

/-!
For any positive integer m the least exponent in c ≤ m P^s
is attained, exceeds 1, and is transcendental. Four exponentials
gives uniqueness of the maximizing numerical pair.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real TwoNorms.Benchmark

noncomputable def adjusted (m : ℕ) (t : RawTriple) : ℝ :=
  (log t.2.2 - log m) / log (supportSize t)

def adjustedBest (m : ℕ) (t : RawTriple) : Prop :=
  Admissible t ∧ ∀ u, Admissible u → adjusted m u ≤ adjusted m t

theorem adjusted_one (t : RawTriple) : adjusted 1 t = quality t := by
  simp [adjusted,quality]

lemma adjusted_eq (m : ℕ) {t : RawTriple} (ht : Admissible t) :
    adjusted m t * log (supportSize t) = log t.2.2 - log m :=
  div_mul_cancel₀ _ (slog_pos ht).ne'

theorem score_test_adjusted {m : ℕ} (hm : 0 < m)
    {t : RawTriple} (ht : Admissible t) (δ : ℝ) :
    (m:ℝ) < ratio δ t ↔ 1+δ < adjusted m t := by
  rw [← Real.log_lt_log_iff (by positivity) (ratio_pos δ ht),log_affine δ ht,
    adjusted,lt_div_iff₀ (slog_pos ht)]
  constructor <;> intro he <;> linarith

theorem score_adjusted {m : ℕ} (hm : 0 < m)
    {t : RawTriple} (ht : Admissible t) :
    ratio (adjusted m t - 1) t = m := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (ratio_pos _ ht))
    (Set.mem_Ioi.mpr (by positivity))
  rw [log_affine _ ht,show 1+(adjusted m t - 1) = adjusted m t by ring,adjusted_eq m ht]
  ring

lemma adjusted_power {m : ℕ} (hm : 0 < m)
    {t : RawTriple} (ht : Admissible t) :
    (supportSize t:ℝ) ^ adjusted m t = (t.2.2:ℝ) / m := by
  have hc := height_pos ht
  have hp := support_pos t
  rw [Real.rpow_def_of_pos (by positivity),mul_comm,adjusted_eq m ht,
      Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by positivity)]

theorem enough_adjusted {m : ℕ} (hm : 0 < m)
    {t : RawTriple} (ht : Admissible t) {δ : ℝ} (hd : 0 < δ)
    (hh : (tower (smallest δ):ℝ) ≤ log t.2.2) : adjusted m t < 1+δ := by
  have hn : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast hm)
  rw [adjusted,div_lt_iff₀ (slog_pos ht)]
  exact lt_of_le_of_lt (sub_le_self _ hn)
    (shifted hd (minimal hd) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 hh)

theorem adjusted_finite {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hd : 0 < δ) {v : RawTriple} (hv : Admissible v)
    (hbetter : (m:ℝ) < ratio δ v) {t : RawTriple} :
    adjustedBest m t ↔ t ∈ candidates (3^tower (smallest δ)) ∧
      ∀ u ∈ candidates (3^tower (smallest δ)), adjusted m u ≤ adjusted m t := by
  have hv' := (score_test_adjusted hm hv _).mp hbetter
  have hvin : v ∈ candidates (3^tower (smallest δ)) :=
    mem_candidates.mpr ⟨hv,lt_of_not_ge (fun h =>
      hv'.not_ge (enough_adjusted hm hv hd (above h)).le)⟩
  constructor
  · rintro ⟨ht,hmax⟩
    refine ⟨mem_candidates.mpr ⟨ht,lt_of_not_ge ?_⟩,fun u hu => hmax _ (mem_candidates.mp hu).1⟩
    intro h
    exact ((enough_adjusted hm ht hd (above h)).trans hv').not_ge (hmax _ hv)
  · rintro ⟨ht,hmax⟩
    refine ⟨(mem_candidates.mp ht).1,fun u hu => ?_⟩
    by_cases h : u.2.2 < 3 ^ tower (smallest δ)
    · exact hmax u (mem_candidates.mpr ⟨hu,h⟩)
    · exact ((enough_adjusted hm hu hd (above (le_of_not_gt h))).trans hv').le.trans
        (hmax _ hvin)

theorem adjusted_attained {m : ℕ} (hm : 0 < m) : ∃ t, adjustedBest m t := by
  obtain ⟨δ,hd,_,v,hv,hbetter⟩ := beats_height zero_lt_one m
  let L := candidates (3^tower (smallest δ))
  have hn : L.toFinset.Nonempty := ⟨witness,List.mem_toFinset.mpr (witness_inside _)⟩
  obtain ⟨t,ht,hm'⟩ := Finset.exists_max_image L.toFinset (adjusted m) hn
  simp only [List.mem_toFinset] at ht hm'
  exact ⟨t,(adjusted_finite hm hd hv hbetter).mpr ⟨ht,hm'⟩⟩

theorem adjusted_gt {m : ℕ} (hm : 0 < m) {t : RawTriple}
    (ht : adjustedBest m t) : 1 < adjusted m t := by
  obtain ⟨δ,hd,_,v,hv,hbetter⟩ := beats_height zero_lt_one m
  exact (lt_add_of_pos_right _ hd).trans
    (((score_test_adjusted hm hv _).mp hbetter).trans_le (ht.2 _ hv))

theorem adjusted_irrational {m : ℕ} (hm : 0 < m) {t : RawTriple}
    (ht : Admissible t) (hgt : 1 < adjusted m t) : Irrational (adjusted m t) := by
  have h : t.1 * t.2.1 ≠ 1 := by
    intro he
    have hh := (score_test_adjusted hm ht 0).mpr (by simpa using hgt)
    rw [trivial_pair ht he] at hh
    have hx : ratio 0 base = 1 := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (ratio_pos _ base_ok))
        (Set.mem_Ioi.mpr zero_lt_one)
      simp [base_score]
    rw [hx] at hh
    exact hh.not_ge (by exact_mod_cast hm)
  rintro ⟨r,hr⟩
  have he := adjusted_eq m ht
  rw [← hr,Rat.cast_def] at he
  have hp := zero_lt_one.trans hgt
  rw [← hr,Rat.cast_def] at hp
  have hd := r.den_pos
  have hn : (0:ℝ) < r.num := by
    exact (div_pos_iff_of_pos_right (by positivity)).mp hp
  have hn' : 0 < r.num := by exact_mod_cast hn
  have hi : (r.num.natAbs:ℤ) = r.num := by omega
  have hn₀ : 0 < r.num.natAbs := by omega
  have hs := support_pos t
  have hc := height_pos ht
  have eq : supportSize t ^ r.num.natAbs * m ^ r.den = t.2.2 ^ r.den := by
    suffices (supportSize t:ℝ)^r.num.natAbs * (m:ℝ)^r.den = (t.2.2:ℝ)^r.den by exact_mod_cast this
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_pow,← Int.cast_natCast r.num.natAbs,hi]
    have he' := congrArg (fun x : ℝ => (r.den:ℝ)*x) he
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)] at he'
    linarith only [he']
  obtain ⟨p,hp',hpab⟩ := Nat.exists_prime_and_dvd h
  have hdiv : p ∣ supportSize t := by
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp',dvd_mul_of_dvd_left hpab _,
      (Nat.mul_pos (Nat.mul_pos ht.1 ht.2.1) hc).ne'⟩)
  have hc' : p ∣ t.2.2 := hp'.dvd_of_dvd_pow (n:=r.den)
    (eq ▸ dvd_mul_of_dvd_left (dvd_pow hdiv hn₀.ne') _)
  have cop : (t.1 * t.2.1).Coprime t.2.2 := by
    rw [← ht.2.2.1]
    exact Nat.Coprime.mul_left (Nat.coprime_self_add_right.mpr ht.2.2.2)
      (Nat.coprime_add_self_left.mpr ht.2.2.2).symm
  have g := Nat.dvd_gcd hpab hc'
  rw [cop.gcd_eq_one] at g
  exact hp'.not_dvd_one g

theorem adjusted_transcendental {m : ℕ} (hm : 0 < m) {t : RawTriple} (ht : Admissible t)
    (h : 1 < adjusted m t) : Transcendental ℚ (adjusted m t) := by
  intro ha
  have h₀ : (0:ℝ) < supportSize t := by exact_mod_cast support_pos t
  have h₁ : (1:ℝ) < supportSize t := by exact_mod_cast support_gt ht
  have hb : IsAlgebraic ℚ ((adjusted m t):ℂ) := IsAlgebraic.algebraMap (A:=ℂ) ha
  have hx : IsAlgebraic ℚ ((supportSize t:ℝ):ℂ) := by
    simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) (supportSize t))
  have g := Setup.gelfondSchneider _ _ hx hb
    ⟨by exact_mod_cast h₀.ne',by exact_mod_cast h₁.ne'⟩ (by
      intro i j he
      apply adjusted_irrational hm ht h
      refine ⟨(i:ℚ)/j, Complex.ofReal_injective ?_⟩
      push_cast
      exact he.symm)
  rw [← Complex.ofReal_cpow h₀.le,adjusted_power hm ht] at g
  apply g
  simpa using (isAlgebraic_ratCast ℚ ((t.2.2:ℚ)/m) (A:=ℂ))

theorem adjusted_unique (four : Four) {m : ℕ} (hm : 0 < m) :
    ∃! pair : ℕ × ℕ, ∃ t, adjustedBest m t ∧ (supportSize t,t.2.2) = pair := by
  obtain ⟨t,ht⟩ := adjusted_attained hm
  refine ⟨(supportSize t,t.2.2),⟨t,ht,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have he := (ht.2 u hu.1).antisymm (hu.2 t ht.1)
  have hs : supportSize u = supportSize t := by
    refine algebraic_pair four (adjusted_irrational hm ht.1 (adjusted_gt hm ht)) hu.1 ht.1 ?_ ?_
    · rw [← he,score_adjusted hm hu.1]
      exact isAlgebraic_natCast _
    · rw [score_adjusted hm ht.1]
      exact isAlgebraic_natCast _
  have hl := adjusted_eq m hu.1
  rw [he,hs,adjusted_eq m ht.1] at hl
  have hc : u.2.2 = t.2.2 := by
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr
      (show (0:ℝ) < u.2.2 by exact_mod_cast height_pos hu.1)) (Set.mem_Ioi.mpr
        (show (0:ℝ) < t.2.2 by exact_mod_cast height_pos ht.1)) (sub_left_inj.mp hl.symm)
  rw [hs,hc]

theorem least_adjusted {m : ℕ} (hm : 0 < m) {t : RawTriple}
    (ht : adjustedBest m t) (r : ℝ) :
    (∀ v, Admissible v → (v.2.2:ℝ) ≤ m * (supportSize v:ℝ)^r) ↔ adjusted m t ≤ r := by
  have he {v : RawTriple} (hv : Admissible v) :
      (v.2.2:ℝ) ≤ m * (supportSize v:ℝ)^r ↔ adjusted m v ≤ r := by
    have hc := height_pos hv
    have hp := support_pos v
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul
      (by positivity) (by positivity),Real.log_rpow (by positivity),adjusted,
      div_le_iff₀ (slog_pos hv)]
    constructor <;> intro hy <;> linarith
  exact ⟨fun h => (he ht.1).mp (h _ ht.1),fun h v hv => (he hv).mpr ((ht.2 v hv).trans h)⟩

#print axioms adjusted_finite
#print axioms adjusted_attained
#print axioms adjusted_gt
#print axioms adjusted_irrational
#print axioms adjusted_transcendental
#print axioms adjusted_unique
#print axioms least_adjusted

end ABCHeight.Direct
