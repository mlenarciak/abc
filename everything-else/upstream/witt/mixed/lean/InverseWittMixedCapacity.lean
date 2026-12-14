import InverseWittMixed

/-! # Testing dominance by a finite family of digit cuts -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset
variable {p h j : ℕ} {a b d : Exp}

lemma energy_add (p : ℕ) (u v : Exp) : energy p (u+v) = energy p u + energy p v := by
  unfold energy
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

lemma energy_single (p j r : ℕ) : energy p (Finsupp.single j r) = (j+1)*(p^j*r) := by
  rw [energy,Finsupp.sum_single_index (by simp),mul_assoc]

lemma weight_single (p j r : ℕ) : wt p (Finsupp.single j r) = p^j*r := by
  rw [wt,Finsupp.sum_single_index (by simp)]

lemma fits_zero (hd : Fits h d) {j : ℕ} (hj : h ≤ j) : d j = 0 :=
  Finsupp.notMem_support_iff.mp (fun hj' => hj.not_gt (hd _ hj'))

lemma capacity_upper (p : ℕ) (hd : Fits h d) : energy p d ≤ lowerCapacity p h (wt p d) := by
  have hf : Fits (h+1) d := fun j hj => Nat.lt_succ_of_lt (hd _ hj)
  have he := energy_stair p hf
  have hb := TopTerm.below_at_top p hf
  rw [fits_zero hd le_rfl,mul_zero,add_zero] at hb
  have hc := lowerCapacity_stair (p:=p) (h:=h) (k:=0) (e:=d) (r:=wt p d) (by simp)
  rw [Nat.succ_mul] at he
  omega

lemma capacity_shift (p k r t : ℕ) :
    lowerCapacity p k (r+p^k*t) = lowerCapacity p k r + k*(p^k*t) := by
  have H (j : ℕ) (hj : j ∈ range k) :
      p^j*((r+p^k*t)/p^j) = p^j*(r/p^j)+p^k*t := by
    have hu := Nat.mod_add_div (r+p^k*t) (p^j)
    have hv := Nat.mod_add_div r (p^j)
    have he : (r+p^k*t) % p^j = r % p^j := by
      obtain ⟨a,ha⟩ := pow_dvd_pow p (mem_range.mp hj).le
      rw [ha,mul_assoc,Nat.add_mul_mod_self_left]
    omega
  rw [lowerCapacity,sum_congr rfl H,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rfl

def prefixExp (j : ℕ) (d : Exp) := d.filter (· < j)
def suffixExp (j : ℕ) (d : Exp) := d.filter (j < ·)

lemma prefix_fits (j : ℕ) (d : Exp) : Fits j (prefixExp j d) :=
  fun _ hi => (mem_filter.mp hi).2

lemma split_exp (j : ℕ) (d : Exp) :
    d = prefixExp j d + Finsupp.single j (d j) + suffixExp j d := by
  ext i
  rcases lt_trichotomy i j with hi|hi|hi
  · simp [prefixExp,suffixExp,hi,hi.ne,hi.not_gt]
  · subst i
    simp [prefixExp,suffixExp]
  · simp [prefixExp,suffixExp,hi,hi.ne',hi.not_gt]

lemma split_energy (p j : ℕ) (d : Exp) :
    energy p d =
      energy p (prefixExp j d)+(j+1)*(p^j*d j)+energy p (suffixExp j d) := by
  conv_lhs => rw [split_exp j d,energy_add,energy_add,energy_single]

lemma split_weight (p j : ℕ) (d : Exp) :
    wt p d = wt p (prefixExp j d)+p^j*d j+wt p (suffixExp j d) := by
  conv_lhs => rw [split_exp j d,wt_add,wt_add,weight_single]

/-- At each occupied position, optimally carrying its lower digits must
gain strictly less than the place value of that position. -/
def Cuts (p : ℕ) (d : Exp) : Prop :=
  ∀ j ∈ d.support,
    lowerCapacity p j (wt p (prefixExp j d)) < energy p (prefixExp j d) + p^j

lemma Cuts.dominates (H : Cuts p d) : Dominates p d := by
  intro e hl hw
  obtain ⟨j,hq,hj⟩ := Finsupp.Colex.lt_iff.mp hl
  change e j < d j at hj
  have he : suffixExp j e = suffixExp j d := by
    ext i
    simp only [suffixExp,Finsupp.filter_apply]
    split
    · exact hq _ ‹_›
    · rfl
  have hs := H j (Finsupp.mem_support_iff.mpr (by omega))
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_lt hj
  have hw' := split_weight p j e
  have hw'' := split_weight p j d
  rw [he] at hw'
  rw [ht,show e j+t+1=e j+(t+1) by omega,mul_add] at hw''
  have hu : wt p (prefixExp j e) ≤ wt p (prefixExp j d)+p^j*(t+1) := by omega
  have hv := (capacity_upper p (prefix_fits j e)).trans (lowerCapacity_mono p j hu)
  rw [capacity_shift] at hv
  rw [split_energy p j e,split_energy p j d,he,ht,
    show e j+t+1=e j+(t+1) by omega,mul_add (p^j),mul_add (j+1),
    Nat.succ_mul j (p^j*(t+1))]
  have hl' : p^j ≤ p^j*(t+1) := by rw [Nat.mul_succ]; omega
  omega

variable [Fact p.Prime]

lemma capacity_realized (p : ℕ) [Fact p.Prime] (k t : ℕ) :
    ∃ d : Exp, Fits (k+1) d ∧ wt p d = t ∧ energy p d = lowerCapacity p (k+1) t := by
  induction k generalizing t with
  | zero =>
    refine ⟨Finsupp.single 0 t,?_,by rw [weight_single]; simp,?_⟩
    · intro i hi
      by_contra hn
      have hne : i ≠ 0 := by omega
      exact Finsupp.mem_support_iff.mp hi (Finsupp.single_eq_of_ne hne)
    · rw [energy_single]
      simp [lowerCapacity]
  | succ k ih =>
    obtain ⟨d,hf,hw,ha⟩ := ih (t % p^(k+1))
    refine ⟨d+Finsupp.single (k+1) (t/p^(k+1)),?_,?_,?_⟩
    · intro i hi
      rw [Finsupp.support_add_eq_union,mem_union] at hi
      rcases hi with hi|hi
      · exact Nat.lt_succ_of_lt (hf _ hi)
      by_contra hn
      have hne : i ≠ k+1 := by omega
      exact Finsupp.mem_support_iff.mp hi (Finsupp.single_eq_of_ne hne)
    · rw [wt_add,hw,weight_single,Nat.mod_add_div]
    · rw [energy_add,ha,energy_single,capacity_decomp p (k+1)]

lemma Dominates.cuts (H : Dominates p d) : Cuts p d := by
  intro j hj
  have ha := Finsupp.mem_support_iff.mp hj
  cases j with
  | zero => simp [lowerCapacity]
  | succ j =>
    let k := j+1
    let r := wt p (prefixExp k d)
    obtain ⟨f,hf,hw,he⟩ := capacity_realized p j (r+p^k)
    let e := f + Finsupp.single k (d k-1) + suffixExp k d
    have hl : toColex e < toColex d := by
      apply Finsupp.Colex.lt_iff.mpr
      refine ⟨k,?_,?_⟩
      · intro t ht
        change e t = d t
        simp [e,suffixExp,ht,ht.ne',fits_zero hf ht.le]
      · change e k < d k
        have hd : d k ≠ 0 := ha
        simp [e,suffixExp,fits_zero hf (le_refl k)]
        omega
    have hd : d k ≠ 0 := ha
    have hi : p^k*(d k-1)+p^k = p^k*d k := by
      rw [← Nat.mul_succ,show (d k-1).succ = d k by omega]
    have hw' : wt p e = wt p d := by
      rw [split_weight p k d]
      unfold e
      rw [wt_add,wt_add,weight_single,hw]
      unfold r
      omega
    have hh := H e hl hw'.le
    have hc := capacity_shift p k r 1
    rw [mul_one] at hc
    change energy p f = lowerCapacity p k (r+p^k) at he
    unfold e at hh
    rw [energy_add,energy_add,energy_single,he,hc,split_energy p k d,← hi,mul_add (k+1),
      Nat.succ_mul k (p^k)] at hh
    change lowerCapacity p k r < energy p (prefixExp k d)+p^k
    omega

theorem dominance_iff_cuts (p : ℕ) [Fact p.Prime] (d : Exp) :
    Dominates p d ↔ Cuts p d := ⟨Dominates.cuts,Cuts.dominates⟩

end ABCHeight.InverseWitt.Mixed
