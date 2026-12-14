import InverseWittMixedAction

/-! # The bound also applies to every initial segment of the leading tuple -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset MvPolynomial TopTerm Mesh
variable {k : Type*} [Field k] {p L j n m h : ℕ} {a b d z : Exp} {P Q R : MP k}

def high (j : ℕ) (d : Exp) : Exp := d.filter (j ≤ ·)

lemma high_low (j : ℕ) (d : Exp) : d = high j d + prefixExp j d := by
  ext i
  by_cases hi : j ≤ i
  · simp [high,prefixExp,hi,hi.not_gt]
  · simp [high,prefixExp,hi,not_le.mp hi]

lemma high_at (j : ℕ) (d : Exp) (i : ℕ) (hi : j ≤ i) : high j d i = d i := by
  simp [high,hi]

lemma high_zero (j : ℕ) (d : Exp) (i : ℕ) (hi : i < j) : high j d i = 0 := by
  simp [high,hi.not_ge]

lemma high_mono (j : ℕ) (H : toColex a ≤ toColex b) :
    toColex (high j a) ≤ toColex (high j b) := by
  rcases H.eq_or_lt with he|hl
  · rw [toColex.injective he]
  obtain ⟨i,hi,ha⟩ := Finsupp.Colex.lt_iff.mp hl
  by_cases h : j ≤ i
  · apply le_of_lt
    apply Finsupp.Colex.lt_iff.mpr
    refine ⟨i,?_,?_⟩
    · intro t ht
      change high j a t = high j b t
      rw [high_at _ _ _ (h.trans ht.le),high_at _ _ _ (h.trans ht.le)]
      exact hi _ ht
    · change high j a i < high j b i
      rw [high_at _ _ _ h,high_at _ _ _ h]
      exact ha
  · apply le_of_eq
    congr 1
    ext t
    by_cases ht : j ≤ t
    · rw [high_at _ _ _ ht,high_at _ _ _ ht]
      exact hi t (by omega)
    · rw [high_zero _ _ _ (not_le.mp ht),high_zero _ _ _ (not_le.mp ht)]

lemma high_fits (j : ℕ) (H : Fits L d) : Fits L (high j d) :=
  fun i hi => H i (mem_filter.mp hi).1

lemma high_le (j : ℕ) (d : Exp) : toColex (high j d) ≤ toColex d := by
  apply Finsupp.toColex_monotone
  intro i
  by_cases hi : j ≤ i
  · rw [high_at _ _ _ hi]
  · rw [high_zero _ _ _ (not_le.mp hi)]
    exact Nat.zero_le _

lemma high_fixed (j : ℕ) (d : Exp) : high j (high j d) = high j d := by
  ext i
  by_cases hi : j ≤ i
  · rw [high_at _ _ _ hi]
  · rw [high_zero _ _ _ (not_le.mp hi),high_zero _ _ _ (not_le.mp hi)]

lemma high_interval (ha : toColex (high j a) ≤ toColex d)
    (hb : toColex d ≤ toColex a) : high j d = high j a := by
  have hh := high_mono j ha
  rw [high_fixed] at hh
  exact toColex.injective (le_antisymm (high_mono j hb) hh)

lemma high_weight (hp : 0 < p) (H : toColex d ≤ toColex a)
    (hw : wt p d ≤ wt p (high j a)) : toColex d ≤ toColex (high j a) := by
  rcases le_total (toColex d) (toColex (high j a)) with he|he
  · exact he
  have hd := high_low j d
  rw [high_interval he H] at hd
  have ht : wt p (prefixExp j d) = 0 := by
    conv_lhs at hw => rw [hd,wt_add]
    omega
  have hu : prefixExp j d = 0 := by
    ext i
    have hh := top_part_le p i (prefixExp j d)
    have hne := pow_pos hp i
    exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero (hh.trans ht.le))).resolve_left hne.ne'
  rw [hu,add_zero] at hd
  exact le_of_eq (congrArg toColex hd)

lemma coeff_high_mul (H : ∀ t ∈ Q.support, Fits j t) (P : MP k) :
    (P*Q).coeff (high j d) = P.coeff (high j d) * Q.coeff 0 := by
  rw [MvPolynomial.coeff_mul]
  rw [sum_eq_single_of_mem (high j d,0) (mem_antidiagonal.mpr (add_zero _))]
  rintro ⟨x,y⟩ hh hn
  change P.coeff x * Q.coeff y = 0
  by_cases h : Q.coeff y = 0
  · rw [h,mul_zero]
  have hxy : x+y=high j d := mem_antidiagonal.mp hh
  have hy : y=0 := by
    ext i
    by_cases hi : i < j
    · have he := DFunLike.congr_fun hxy i
      rw [Finsupp.add_apply,high_zero _ _ i hi] at he
      simp only [Finsupp.zero_apply]
      omega
    · exact fits_zero (H y (mem_support_iff.mpr h)) (not_lt.mp hi)
  subst y
  rw [add_zero] at hxy
  exact (hn (Prod.ext hxy rfl)).elim

variable [Fact p.Prime] [Infinite k] [CharP k p]

lemma act_coeff_low (D : WittVector p k) (hj : j ≤ L) (hf : Fits L d) (c : k) :
    (act L D (monomial d c)).coeff (high j d) =
      eval D.coeff (monomial (prefixExp j d) c) := by
  have hm : monomial d c = monomial (high j d) 1 * monomial (prefixExp j d) c := by
    rw [monomial_mul_monomial,one_mul,← high_low]
  have hl : Fits L (prefixExp j d) := fun i hi => (prefix_fits j d i hi).trans_le hj
  have hw : act L D (monomial (prefixExp j d) c) = act j D (monomial (prefixExp j d) c) := by
    apply MvPolynomial.funext
    intro v
    change eval (WittVector.mk p v).coeff _ = eval (WittVector.mk p v).coeff _
    rw [act_eval (mono_box p hl c),act_eval (mono_box p (prefix_fits j d) c)]
  have he : ∀ t ∈ (act L D (monomial (prefixExp j d) c)).support, Fits j t := by
    rw [hw]
    exact fun _ ht => (act_box (mono_box p (prefix_fits j d) c) D _ ht).1
  rw [hm,act,map_mul]
  change ((act L D (monomial (high j d) 1)) * act L D (monomial (prefixExp j d) c)).coeff _ = _
  rw [coeff_high_mul he,coeff_act_mono D (high_fits _ hf),one_mul,coeff_act_zero D hl]

lemma act_detects (B : Bound a Q) (ha : a ∈ Q.support) (hj : j ≤ L)
    (hf : ∀ e ∈ Q.support, Fits L e) :
    ∃ D : WittVector p k, high j a ∈ (act L D Q).support := by
  classical
  let z := high j a
  let A := Q.support.filter (fun t => toColex z ≤ toColex t)
  have he (D : WittVector p k) :
      eval D.coeff (selectTerms Q A) =
      eval D.coeff (monomial z 1) * (act L D Q).coeff z := by
    unfold A selectTerms
    conv_rhs => rw [Q.as_sum,act,map_sum,coeff_sum]
    rw [map_sum,sum_filter,Finset.mul_sum]
    refine sum_congr rfl fun e ht => ?_
    change _ = _ * (act L D (monomial e (Q.coeff e))).coeff z
    by_cases hl : toColex z ≤ toColex e
    · rw [ite_eq_left hl]
      have hh : high j e = z := high_interval hl (B e ht)
      rw [← hh,act_coeff_low D hj (hf e ht),← map_mul,monomial_mul_monomial,one_mul,← high_low]
    · have hn : z ∉ (act L D (monomial e (Q.coeff e))).support :=
        fun ht' => hl (bound_act_mono D (hf e ht) (Q.coeff e) _ ht')
      rw [ite_eq_right hl,notMem_support_iff.mp hn,mul_zero]
  by_contra! hbad
  have ht : selectTerms Q A = 0 := by
    apply MvPolynomial.funext
    intro v
    change eval (WittVector.mk p v).coeff _ = _
    rw [he,notMem_support_iff.mp (hbad _),mul_zero,map_zero]
  have ha' := (mem_selectTerms Q A a).mpr ⟨mem_filter.mpr ⟨ha,high_le j a⟩,ha⟩
  rw [ht,support_zero] at ha'
  exact notMem_empty _ ha'

end ABCHeight.InverseWitt.Mixed
