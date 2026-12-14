import InverseWittMixedLex

/-! # A mixed degree lower bound for arbitrarily many Witt slots -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset
variable {k : Type*} [Field k] {p h n m i N : ℕ} {Q R : MP k} {a z d : Exp}

/-- Energy is the maximal possible weight after opposing the chart termwise. -/
def energy (p : ℕ) (e : Exp) : ℕ := e.sum fun j l => (j+1)*p^j*l

lemma energy_stair (p : ℕ) (hf : Fits (h+1) d) :
    stairWt p h d + energy p d = (h+1)*wt p d := by
  unfold stairWt energy wt
  rw [Finsupp.sum,Finsupp.sum,Finsupp.sum,← sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := hf j hj
  rw [stair,← add_mul,← add_mul,show h-j+(j+1)=h+1 by omega,mul_assoc]

/-- A scalar coefficient fingerprint on the two-dimensional monomial projection. -/
def Visible (p : ℕ) (Q : MP k) (z : Exp) : Prop :=
  (∑ e ∈ Q.support with wt p e = wt p z ∧ energy p e = energy p z, Q.coeff e) ≠ 0

/-- Among lexicographically smaller exponents of no greater weight,
the energy of the specified exponent is strictly largest. -/
def Dominates (p : ℕ) (z : Exp) : Prop :=
  ∀ e : Exp, toColex e < toColex z → wt p e ≤ wt p z → energy p e < energy p z

lemma Dominates.visible (H : Dominates p z) (B : Bound z Q) (hz : z ∈ Q.support) :
    Visible p Q z := by
  unfold Visible
  rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨hz,rfl,rfl⟩)]
  · exact MvPolynomial.mem_support_iff.mp hz
  · intro e he he'
    obtain ⟨he,hw,ha⟩ := mem_filter.mp he
    have := H e (lt_of_le_of_ne (B e he) (toColex.injective.ne he')) hw.le
    omega

variable [Fact p.Prime] [Infinite k] [CharP k p]

omit [CharP k p] in
lemma translated_zero (hQ : ∀ e ∈ Q.support, Fits (h+1) e) :
    translated h Q (0 : WittVector p k) = Q := by
  apply MvPolynomial.funext
  intro v
  change MvPolynomial.eval (WittVector.mk p v).coeff _ = _
  rw [TopTerm.plain_eval hQ,add_zero]
  rfl

lemma visible_column (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hz : z ∈ Q.support) (hv : Visible p Q z) :
    ((plane h (layer p Q (wt p z)) (0 : WittVector p k)).coeff 0).coeff
      (stairWt p h z) ≠ 0 := by
  have hf : ∀ e ∈ (layer p Q (wt p z)).support, Fits (h+1) e :=
    fun e he => hQ e ((mem_layer ..).mp he).1
  rw [plane_column,translated_zero hf,Polynomial.finsetSum_coeff]
  refine (ne_of_eq_of_ne ?_ hv)
  rw [sum_filter,sum_filter]
  have hw : (layer p Q (wt p z)).support = Q.support.filter (fun e => wt p e = wt p z) := by
    ext e
    rw [mem_layer,mem_filter]
  rw [hw,sum_filter]
  refine sum_congr rfl fun e he => ?_
  by_cases hh : wt p e = wt p z
  · rw [ite_eq_left hh,add_zero,ite_eq_left hh,Polynomial.coeff_C_mul_X_pow]
    have ha := energy_stair p (hQ e he)
    have hb := energy_stair p (hQ z hz)
    rw [hh] at ha
    by_cases hel : energy p e = energy p z
    · rw [ite_eq_left (show stairWt p h z = stairWt p h e by omega),ite_eq_left ⟨hh,hel⟩]
      rw [layer,coeff_selectTerms,ite_eq_left (mem_filter.mpr ⟨he,hh⟩)]
    · rw [ite_eq_right (show stairWt p h z ≠ stairWt p h e by omega),
        ite_eq_right (fun he' => hel he'.2)]
  · rw [ite_eq_right hh,ite_eq_right (fun he' => hh he'.1)]

lemma visible_floor (F : Flag p h n m Q z N i d) (hz : z ∈ Q.support)
    (hv : Visible p Q z) :
    energy p z ≤ Index p i d := by
  have hI : wt p z ∈ residueIndex p Q z :=
    mem_filter.mpr ⟨mem_image_of_mem _ hz,wt_mod p z⟩
  have hs : ∀ e ∈ (chart p h Q (wt p z)).support, Index p (wt p z) e ≤ Index p i d :=
    fun e he => (F.lead.2 _ e ⟨hI,he⟩).1
  by_contra! hbad
  have hw := energy_stair p (F.fits z hz)
  have hc := (curve_order F.fits hs (0 : WittVector p k) 0).1 (stairWt p h z) (by omega)
  rw [along,map_zero,mul_zero,← Polynomial.coeff_zero_eq_eval_zero] at hc
  exact visible_column F.fits hz hv hc

lemma charge (F : Flag p h n m Q z N i d) (B : Bound a Q) :
    ∃ e : Exp, toColex e ≤ toColex a ∧ energy p e = Index p i d ∧
      wt p e + p*tailWt p d = i ∧ wt p e ≤ n ∧ wt p e ≤ m ∧
      wt p e + energy p e ≤ n+m := by
  obtain ⟨hl,R,hR⟩ := F.lead.pivot F.tailSize F.fits
  obtain ⟨e,he,hwt,hst⟩ := plane_support hR
  have hf : ∀ t ∈ (layer p Q i).support, Fits (h+1) t :=
    fun t ht => F.fits t ((mem_layer ..).mp ht).1
  have hb : Bound a (layer p Q i) := fun t ht => B t ((mem_layer ..).mp ht).1
  have ha := energy_stair p (TopTerm.plain_fits _ h R e he)
  have hh := congrArg (fun t => (h+1)*t) hwt
  rw [mul_add] at hh
  have hh' : energy p e = Index p i d := by omega
  obtain ⟨r,s,hd,_,hr,hs,_⟩ := endpoint_split_at F.small F.other F.endSize F.lead
  refine ⟨e,hb.translate hf R e he,hh',hwt,by omega,by omega,?_⟩
  rw [hh',Index,end_wt_split p d,hd,mul_add,mul_add]
  omega

/-- Every visible term, even a nonleading one, incurs a simultaneous
charge on both charts from one exponent below the lexicographic bound. -/
theorem witness (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R)
    (B : Bound a Q) (hz : z ∈ Q.support) (hv : Visible p Q z) :
    ∃ e : Exp, toColex e ≤ toColex a ∧ energy p z ≤ energy p e ∧
      wt p e % p = z 0 % p ∧ wt p e ≤ n ∧ wt p e ≤ m ∧
      wt p e + energy p e ≤ n+m := by
  obtain ⟨N,i,d,F⟩ := flag_exists hQ hn hm he hz
  obtain ⟨e,hl,ha,hw,hn',hm',hc⟩ := charge F B
  exact ⟨e,hl,(visible_floor F hz hv).trans_eq ha.symm,by
    rw [← F.residue,← hw,Nat.add_mul_mod_self_left],hn',hm',hc⟩

/-- A two-sided price, linear in the whole leading tuple. -/
theorem leading (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R)
    (B : Bound z Q) (hz : z ∈ Q.support) (H : Dominates p z) :
    wt p z ≤ n ∧ wt p z ≤ m ∧ wt p z + energy p z ≤ n+m := by
  obtain ⟨e,hl,ha,_,hn',hm',hc⟩ := witness hQ hn hm he B hz (H.visible B hz)
  have hw : wt p z ≤ wt p e := by
    by_contra! hbad
    have hne : e ≠ z := fun heq => ne_of_lt hbad (congrArg (wt p) heq)
    exact not_lt_of_ge ha (H e (lt_of_le_of_ne hl (toColex.injective.ne hne)) hbad.le)
  exact ⟨hw.trans hn',hw.trans hm',(Nat.add_le_add hw ha).trans hc⟩

end ABCHeight.InverseWitt.Mixed
