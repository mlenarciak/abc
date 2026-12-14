import InverseWittMixedCapacity

/-! # The mixed criterion as a bound on cumulative base-p carries -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open Finset
variable {p h j : ℕ} {a b d : Exp}

lemma below_prefix (p j : ℕ) (d : Exp) : belowWt p j d = wt p (prefixExp j d) := by
  rw [belowWt,wt,Finsupp.sum]
  change _ = ∑ t ∈ d.support.filter (· < j), p^t * prefixExp j d t
  rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t < j <;> simp [prefixExp,ht]

lemma below_prefix_le (p : ℕ) (d : Exp) {i : ℕ} (hi : i ≤ j) :
    belowWt p i (prefixExp j d) = belowWt p i d := by
  rw [below_prefix,below_prefix]
  congr 1
  ext t
  by_cases ht : t < i
  · simp [prefixExp,ht,ht.trans_le hi]
  · simp [prefixExp,ht]

def carries (p j : ℕ) (d : Exp) :=
  ∑ t ∈ range j, p^t*(belowWt p t d / p^t)

lemma capacity_carries (p j : ℕ) (d : Exp) :
    lowerCapacity p j (wt p (prefixExp j d)) =
      energy p (prefixExp j d) + carries p j d := by
  let f := prefixExp j d
  have hf : Fits (j+1) f := fun t ht => Nat.lt_succ_of_lt (prefix_fits j d t ht)
  have he := energy_stair p hf
  have hs := stair_sum p j f
  have hb : belowWt p j f = wt p f := by
    exact (below_prefix_le p d le_rfl).trans (below_prefix p j d)
  have hh (t : ℕ) (ht : t ∈ range j) :
      p^t*(wt p f / p^t) + belowWt p t f = wt p f + p^t*(belowWt p t d / p^t) := by
    obtain ⟨c,hc⟩ := belowWt_split p t f
    have hu := Nat.mod_add_div (wt p f) (p^t)
    have hv := Nat.mod_add_div (belowWt p t f) (p^t)
    have hw : wt p f % p^t = belowWt p t f % p^t := by
      conv_lhs => rw [hc,Nat.add_mul_mod_self_left]
    rw [← below_prefix_le p d (mem_range.mp ht).le]
    change _ = _ + p^t*(belowWt p t f / p^t)
    omega
  have ha := sum_congr rfl hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul] at ha
  change lowerCapacity p j (wt p f) + _ = j*wt p f + carries p j d at ha
  rw [Nat.succ_mul] at he
  change lowerCapacity p j (wt p f) = energy p f + carries p j d
  omega

lemma cuts_iff_carries (p : ℕ) (d : Exp) :
    Cuts p d ↔ ∀ j ∈ d.support, carries p j d < p^j := by
  simp only [Cuts,capacity_carries,Nat.add_lt_add_iff_left]

/-- Every partial carry through the penultimate slot is allowed up to p-1, and
the two highest exponents themselves are unrestricted. -/
lemma cuts_of_subcritical (hf : Fits (h+1) d)
    (H : ∀ i < h, belowWt p i d < p^(i+1)) : Cuts p d := by
  have ha (j : ℕ) (hj : j ≤ h) : carries p j d < p^j := by
    induction j with
    | zero => simp [carries]
    | succ i ih =>
      have hb := H i hj
      rw [pow_succ] at hb
      have hd := Nat.div_lt_of_lt_mul hb
      have ht := Nat.mul_le_mul_right (p^i) hd
      rw [Nat.succ_mul,mul_comm (belowWt p i d / p^i)] at ht
      have hh := ih (by omega)
      rw [carries,sum_range_succ,pow_succ']
      unfold carries at hh
      omega
  exact (cuts_iff_carries p d).mpr (fun j hj => ha j (by have := hf j hj;omega))

lemma below_single (p i j r : ℕ) :
    belowWt p i (Finsupp.single j r) = if j < i then p^j*r else 0 := by
  by_cases hr : r = 0
  · simp [hr,belowWt]
  · simp [belowWt,hr]

lemma below_add (p j : ℕ) (a b : Exp) :
    belowWt p j (a+b) = belowWt p j a + belowWt p j b := by
  rw [below_prefix,below_prefix,below_prefix]
  unfold prefixExp
  rw [Finsupp.filter_add,wt_add]

/-- The tuple on three consecutive slots j+2,j+1,j in descending order. -/
def triple (j b c r : ℕ) : Exp :=
  Finsupp.single (j+2) b + Finsupp.single (j+1) c + Finsupp.single j r

lemma triple_fits (j b c r : ℕ) : Fits (j+2+1) (triple j b c r) := by
  intro i hi
  by_contra hn
  apply Finsupp.mem_support_iff.mp hi
  simp [triple,show i ≠ j+2 by omega,show i ≠ j+1 by omega,show i ≠ j by omega]

lemma triple_below (p j b c r : ℕ) {i : ℕ} (hi : i < j+2) :
    belowWt p i (triple j b c r) = if j < i then p^j*r else 0 := by
  rw [triple,below_add,below_add,below_single,below_single,below_single,
    ite_eq_right (not_lt.mpr hi.le),ite_eq_right (show ¬ (j+1 < i) by omega),zero_add,zero_add]

theorem triple_cuts {b c r : ℕ} (hp : 0 < p) (hr : r < p^2) :
    Cuts p (triple j b c r) := by
  apply cuts_of_subcritical (triple_fits j b c r)
  intro i hi
  rw [triple_below p j b c r hi]
  split
  · rw [show i+1 = j+2 by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left hr (pow_pos hp _)
  · exact pow_pos hp _

theorem triple_cuts_iff {b c r : ℕ} (hp : 0 < p) (hb : 0 < b) :
    Cuts p (triple j b c r) ↔ r < p^2 := by
  refine ⟨?_,fun hr => triple_cuts hp hr⟩
  intro H
  have hj : j+2 ∈ (triple j b c r).support := by
    simp [triple,hb.ne']
  have h := (cuts_iff_carries ..).mp H _ hj
  rw [carries,sum_range_succ,triple_below p j b c r (Nat.lt_succ_self _),
    ite_eq_left (Nat.lt_succ_self _),pow_succ p (j+1)] at h
  have hs : p^(j+1)*(p^j*r / p^(j+1)) < p^(j+1)*p :=
    lt_of_le_of_lt (Nat.le_add_left _ _) h
  have hu := Nat.lt_of_mul_lt_mul_left hs
  have hv := (Nat.div_lt_iff_lt_mul (pow_pos hp _)).mp hu
  rw [mul_comm p,pow_succ,mul_assoc,← pow_two] at hv
  exact Nat.lt_of_mul_lt_mul_left hv

end ABCHeight.InverseWitt.Mixed
