import SquarefreeLogs

/-!
The maximum of log c / log rad(abc). The comparison of two
nontrivial qualities uses four exponentials. Attainment and
transcendence have separate proofs.
-/

namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real TwoNorms.Benchmark

noncomputable def quality (t : RawTriple) : ℝ := log t.2.2 / log (supportSize t)

theorem support_gt {t : RawTriple} (ht : Admissible t) : 1 < supportSize t := by
  have he : supportSize t = UniqueFactorizationMonoid.radical (t.1*t.2.1*t.2.2) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  rw [he,Nat.one_lt_radical_iff]
  refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ (Nat.mul_pos ht.1 ht.2.1))
  rw [← ht.2.2.1]
  have ha := ht.1
  have hb := ht.2.1
  omega

theorem slog_pos {t : RawTriple} (ht : Admissible t) : 0 < log (supportSize t) :=
  Real.log_pos (by exact_mod_cast support_gt ht)

theorem clog_pos {t : RawTriple} (ht : Admissible t) : 0 < log t.2.2 := by
  have hh : 1 < t.2.2 := by
    rw [← ht.2.2.1]
    have ha := ht.1
    have hb := ht.2.1
    omega
  exact Real.log_pos (by exact_mod_cast hh)

lemma quality_pos {t : RawTriple} (ht : Admissible t) :
    0 < quality t := div_pos (clog_pos ht) (slog_pos ht)

lemma quality_eq {t : RawTriple} (ht : Admissible t) :
    quality t * log (supportSize t) = log t.2.2 :=
  div_mul_cancel₀ _ (slog_pos ht).ne'

theorem quality_irrational {t : RawTriple} (ht : Admissible t)
    (h : t.1 * t.2.1 ≠ 1) : Irrational (quality t) := by
  rintro ⟨r,hr⟩
  have he := quality_eq ht
  rw [← hr,Rat.cast_def] at he
  have hp := quality_pos ht
  rw [← hr,Rat.cast_def] at hp
  have hd := r.den_pos
  have hn : (0:ℝ) < r.num := by
    exact (div_pos_iff_of_pos_right (by positivity)).mp hp
  have hn' : 0 < r.num := by exact_mod_cast hn
  have hi : (r.num.natAbs:ℤ) = r.num := by omega
  have hn₀ : 0 < r.num.natAbs := by omega
  have hs := support_pos t
  have hc := height_pos ht
  have eq : supportSize t ^ r.num.natAbs = t.2.2 ^ r.den := by
    suffices (supportSize t:ℝ)^r.num.natAbs = (t.2.2:ℝ)^r.den by exact_mod_cast this
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow,Real.log_pow,← Int.cast_natCast r.num.natAbs,hi,← he,
      ← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨p,hp',hpab⟩ := Nat.exists_prime_and_dvd h
  have hdiv : p ∣ supportSize t := by
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp',dvd_mul_of_dvd_left hpab _,
      (Nat.mul_pos (Nat.mul_pos ht.1 ht.2.1) hc).ne'⟩)
  have hc' : p ∣ t.2.2 := hp'.dvd_of_dvd_pow (n:=r.den)
    (eq ▸ dvd_pow hdiv hn₀.ne')
  have cop : (t.1 * t.2.1).Coprime t.2.2 := by
    rw [← ht.2.2.1]
    exact Nat.Coprime.mul_left (Nat.coprime_self_add_right.mpr ht.2.2.2)
      (Nat.coprime_add_self_left.mpr ht.2.2.2).symm
  have g := Nat.dvd_gcd hpab hc'
  rw [cop.gcd_eq_one] at g
  exact hp'.not_dvd_one g

theorem power_of_quality {t : RawTriple} (ht : Admissible t) :
    (supportSize t:ℝ) ^ quality t = t.2.2 := by
  have hp := support_pos t
  have hc := height_pos ht
  rw [Real.rpow_def_of_pos (by positivity),mul_comm,quality_eq ht,
    Real.exp_log (by positivity)]

theorem quality_transcendental {t : RawTriple} (ht : Admissible t)
    (h : t.1 * t.2.1 ≠ 1) : Transcendental ℚ (quality t) := by
  intro ha
  have h₀ : (0:ℝ) < supportSize t := by exact_mod_cast support_pos t
  have h₁ : (1:ℝ) < supportSize t := by exact_mod_cast support_gt ht
  have hb : IsAlgebraic ℚ ((quality t):ℂ) := IsAlgebraic.algebraMap (A:=ℂ) ha
  have hx : IsAlgebraic ℚ ((supportSize t:ℝ):ℂ) := by
    simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) (supportSize t))
  have g := Setup.gelfondSchneider _ _ hx hb
    ⟨by exact_mod_cast h₀.ne',by exact_mod_cast h₁.ne'⟩ (by
      intro i j he
      apply quality_irrational ht h
      refine ⟨(i:ℚ)/j, Complex.ofReal_injective ?_⟩
      push_cast
      exact he.symm)
  rw [← Complex.ofReal_cpow h₀.le,power_of_quality ht] at g
  apply g
  simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) t.2.2)

private lemma signed_logs_independent {t u : RawTriple}
    (ht : Admissible t) (h : supportSize t < supportSize u) :
    LinearIndependent ℚ ![((log (supportSize u)):ℂ),((log (supportSize t)):ℂ)] := by
  have e : supportSize (1,1,1) = 1 := by
    simp [supportSize,radical]
  have hi := three_logs_independent (t:=(1,1,1)) (by rw [e]; exact support_gt ht) h
  simpa [logDiff,e] using hi

private theorem score_power_algebraic {t : RawTriple} (ht : Admissible t)
    {r : ℝ} (ha : IsAlgebraic ℚ (ratio (r-1) t)) :
    ∀ j : Fin 2, IsAlgebraic ℚ
      (Complex.exp (((log (supportSize t)):ℂ) * ![(r:ℂ),1] j)) := by
  have hp := support_pos t
  have hc := height_pos ht
  have hx : IsAlgebraic ℚ ((supportSize t:ℝ)^r) := by
    have e : (t.2.2:ℝ)*(ratio (r-1) t)⁻¹ = (supportSize t:ℝ)^r := by
      change (t.2.2:ℝ)*((t.2.2:ℝ)/(supportSize t:ℝ)^(1+(r-1)))⁻¹ = _
      rw [show 1+(r-1)=r by ring,inv_div,mul_div_cancel₀ _ (by positivity)]
    rw [← e]
    exact (isAlgebraic_natCast _).mul ha.inv
  intro j
  fin_cases j
  · change IsAlgebraic ℚ (Complex.exp (((log (supportSize t)):ℂ) * (r:ℂ)))
    rw [← Complex.ofReal_mul,← Complex.ofReal_exp,← Real.rpow_def_of_pos (by positivity)]
    exact IsAlgebraic.algebraMap (A:=ℂ) hx
  · change IsAlgebraic ℚ (Complex.exp (((log (supportSize t)):ℂ) * 1))
    rw [mul_one,← Complex.ofReal_exp,Real.exp_log (by positivity),Complex.ofReal_natCast]
    exact isAlgebraic_natCast _

theorem algebraic_pair (four : Four) {r : ℝ} (hirr : Irrational r)
    {t u : RawTriple} (ht : Admissible t) (hu : Admissible u)
    (hat : IsAlgebraic ℚ (ratio (r-1) t)) (hau : IsAlgebraic ℚ (ratio (r-1) u)) :
    supportSize t = supportSize u := by
  have hy : LinearIndependent ℚ ![(r:ℂ),1] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero,?_⟩
    intro q hq
    change q • (1 : ℂ) = (r:ℂ) at hq
    apply hirr
    refine ⟨q, Complex.ofReal_injective ?_⟩
    simpa [Rat.smul_def] using hq
  have fail {a b : RawTriple} (haa : Admissible a) (hbb : Admissible b)
      (ha : IsAlgebraic ℚ (ratio (r-1) a)) (hb : IsAlgebraic ℚ (ratio (r-1) b))
      (h : supportSize a < supportSize b) : False := by
    obtain ⟨i,j,hij⟩ := four _ _ (signed_logs_independent haa h) hy
    fin_cases i
    · exact hij (score_power_algebraic hbb hb j)
    · exact hij (score_power_algebraic haa ha j)
  exact le_antisymm (le_of_not_gt (fail hu ht hau hat)) (le_of_not_gt (fail ht hu hat hau))

theorem quality_one_score {t : RawTriple} (ht : Admissible t) :
    ratio (quality t-1) t = 1 := by
  have hc := height_pos ht
  change (t.2.2:ℝ)/(supportSize t:ℝ)^(1+(quality t-1)) = 1
  rw [show 1+(quality t-1) = quality t by ring,power_of_quality ht,div_self (by positivity)]

lemma trivial_pair {t : RawTriple} (ht : Admissible t) (h : t.1 * t.2.1 = 1) : t = base := by
  obtain ⟨a,b,c⟩ := t
  change 0 < a ∧ 0 < b ∧ a+b=c ∧ a.Coprime b at ht
  change a * b = 1 at h
  have ha : a = 1 := Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_mul_right a b)
  have hb : b = 1 := Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_mul_left b a)
  have hc : c = 2 := by rw [← ht.2.2.1,ha,hb]
  rw [ha,hb,hc]
  rfl

theorem same_quality (four : Four) {t u : RawTriple}
    (ht : Admissible t) (hu : Admissible u) (he : quality t = quality u) :
    (supportSize t,t.2.2) = (supportSize u,u.2.2) := by
  have hs : supportSize t = supportSize u := by
    have e₁ : IsAlgebraic ℚ (ratio (quality t-1) t) := by
      rw [quality_one_score ht]
      exact isAlgebraic_one
    have e₂ : IsAlgebraic ℚ (ratio (quality t-1) u) := by
      rw [he,quality_one_score hu]
      exact isAlgebraic_one
    by_cases h : t.1 * t.2.1 = 1
    · by_cases h' : u.1 * u.2.1 = 1
      · rw [trivial_pair ht h,trivial_pair hu h']
      · exact algebraic_pair four (he.symm ▸ quality_irrational hu h') ht hu e₁ e₂
    · exact algebraic_pair four (quality_irrational ht h) ht hu e₁ e₂
  have e : log t.2.2 = log u.2.2 := by
    rw [← quality_eq ht,← quality_eq hu,hs,he]
  have hc : t.2.2 = u.2.2 := by
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr
      (show (0:ℝ) < t.2.2 by exact_mod_cast height_pos ht)) (Set.mem_Ioi.mpr
        (show (0:ℝ) < u.2.2 by exact_mod_cast height_pos hu)) e
  rw [hs,hc]

theorem switch_value {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (four : Four) (hs : isSwitch δ) {t : RawTriple} (ht : globalBest δ t) :
    Transcendental ℚ (ratio δ t) := by
  intro ha
  have hirr : Irrational (1+δ) := by
    rintro ⟨r,hr⟩
    exact (switch_transcendental hd hd' hs).2 (hr ▸ isAlgebraic_ratCast ℚ r)
  have eq {x : RawTriple} (hx : globalBest δ x) : IsAlgebraic ℚ (ratio (1+δ-1) x) := by
    rw [show 1+δ-1=δ by ring,show ratio δ x = ratio δ t from
      (ht.2 _ hx.1).antisymm (hx.2 _ ht.1)]
    exact ha
  obtain ⟨u,v,hu,hv,hdiff⟩ := hs
  exact hdiff (algebraic_pair four hirr hu.1 hv.1 (eq hu) (eq hv))

def qualityRecord (t : RawTriple) : Prop :=
  Admissible t ∧ ∀ u, Admissible u → quality u ≤ quality t

theorem witness_quality : 1+1/8 < quality witness := by
  have he := witness_log (1/8)
  rw [log_affine _ witness_ok] at he
  rw [quality, lt_div_iff₀ (slog_pos witness_ok)]
  linarith only [he, Real.log_three_gt_d9, Real.log_two_lt_d9]

theorem quality_tail {t : RawTriple} (ht : Admissible t)
    (hh : (tower 38:ℝ) ≤ log t.2.2) : quality t < 1+1/8 :=
  (div_lt_iff₀ (slog_pos ht)).mpr
    (shifted (ε:=1/8) (by norm_num) (by norm_num [Adequate] : Adequate (1/8) 38)
      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 hh)

theorem quality_finite {t : RawTriple} :
    qualityRecord t ↔ t ∈ candidates (3^tower 38) ∧
      ∀ u ∈ candidates (3^tower 38), quality u ≤ quality t := by
  constructor
  · rintro ⟨ht,hmax⟩
    refine ⟨mem_candidates.mpr ⟨ht,lt_of_not_ge ?_⟩,fun u hu => hmax _ (mem_candidates.mp hu).1⟩
    intro h
    exact ((quality_tail ht (above h)).trans witness_quality).not_ge (hmax _ witness_ok)
  · rintro ⟨ht,hmax⟩
    refine ⟨(mem_candidates.mp ht).1,fun u hu => ?_⟩
    by_cases h : u.2.2 < 3 ^ tower 38
    · exact hmax u (mem_candidates.mpr ⟨hu,h⟩)
    · exact ((quality_tail hu (above (le_of_not_gt h))).trans witness_quality).le.trans
        (hmax _ (witness_inside 38))

theorem quality_attained : ∃ t, qualityRecord t := by
  let L := candidates (3^tower 38)
  have hn : L.toFinset.Nonempty := ⟨witness,List.mem_toFinset.mpr (witness_inside 38)⟩
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image L.toFinset quality hn
  simp only [List.mem_toFinset] at ht hm
  exact ⟨t,quality_finite.mpr ⟨ht,hm⟩⟩

theorem record_transcendental {t : RawTriple} (h : qualityRecord t) :
    Transcendental ℚ (quality t) := by
  refine quality_transcendental h.1 (fun ht => ?_)
  have hb : quality base = 1 := by
    have e : supportSize base = 2 := by
      rw [show base=(1,1,2) by rfl]
      simp [supportSize,radical,Nat.prime_two.primeFactors]
    rw [quality,e,show base.2.2=2 by rfl,div_self (by positivity)]
  have he := witness_quality.trans_le (h.2 witness witness_ok)
  rw [trivial_pair h.1 ht,hb] at he
  norm_num at he

theorem unique_quality_record (four : Four) :
    ∃! pair : ℕ × ℕ, ∃ t, qualityRecord t ∧ (supportSize t,t.2.2) = pair := by
  obtain ⟨t,ht⟩ := quality_attained
  refine ⟨(supportSize t,t.2.2),⟨t,ht,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact same_quality four hu.1 ht.1 ((ht.2 u hu.1).antisymm (hu.2 t ht.1))

#print axioms quality_irrational
#print axioms quality_transcendental
#print axioms algebraic_pair
#print axioms same_quality
#print axioms switch_value
#print axioms quality_finite
#print axioms quality_attained
#print axioms record_transcendental
#print axioms unique_quality_record

end ABCHeight.Direct
