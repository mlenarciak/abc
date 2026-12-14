import WittExchangeStep

/-! # Iterating the decrement below the highest varying slot -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Exchange

open Finset
variable {p h j t : ℕ} {a e : Exp}

lemma top_le_colex (ha : Fits (h+1) a) (hl : toColex e < toColex a) : e h ≤ a h := by
  obtain ⟨i,hi,hlt⟩ := Finsupp.Colex.lt_iff.mp hl
  change e i < a i at hlt
  have hh := ha i (Finsupp.mem_support_iff.mpr (by omega))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hh) with he|he
  · subst i; exact hlt.le
  · exact le_of_eq (hi _ he)

lemma upper_charge (p h : ℕ) (d : Exp) : (h+1)*(p^h*d h) ≤ energy p d := by
  by_cases hh : h ∈ d.support
  · rw [energy,Finsupp.sum,← mul_assoc]
    exact single_le_sum (f:=fun i => (i+1)*p^i*d i) (fun _ _ => Nat.zero_le _) hh
  · rw [Finsupp.notMem_support_iff.mp hh,mul_zero,mul_zero]
    exact Nat.zero_le _

def low (u v : ℕ) : Exp := Finsupp.single 0 u+Finsupp.single 1 v

lemma low_wt (p u v : ℕ) : wt p (low u v) = u+p*v := by
  rw [low,wt_add,weight_single,weight_single,pow_one,pow_zero,one_mul]

lemma low_A (p u v : ℕ) : energy p (low u v) = u+2*(p*v) := by
  rw [low,energy_add,energy_single,energy_single,pow_one,pow_zero,one_mul,zero_add,one_mul]

lemma low_lt {u v u' v' : ℕ} (H : v'<v ∨ v'=v ∧ u'<u) :
    toColex (low u' v') < toColex (low u v) := by
  rcases H with h|⟨rfl,h⟩
  · apply Finsupp.Colex.lt_iff.mpr
    refine ⟨1,?_,?_⟩
    · intro i hi
      change low u' v' i = low u v i
      simp [low,hi.ne',show i ≠ 0 by omega]
    · change low u' v' 1 < low u v 1
      simpa [low]
  · have hh : toColex (Finsupp.single (0:ℕ) u') < toColex (Finsupp.single 0 u) := by
      apply Finsupp.Colex.lt_iff.mpr
      refine ⟨0,?_,?_⟩
      · intro i hi
        change Finsupp.single (0:ℕ) u' i = Finsupp.single 0 u i
        simp [hi.ne']
      · simpa using h
    exact add_lt_add_left hh (toColex (Finsupp.single 1 _))

lemma low_split (hh : 2 ≤ h) (he : Fits (h+1) e) (hm : ∀ j, j+2<h → e (j+2)=0) :
    e = low (e 0) (e 1) + Finsupp.single h (e h) := by
  ext i
  match i with
  | 0 => simp [low,show (0:ℕ) ≠ h by omega]
  | 1 => simp [low,show (1:ℕ) ≠ h by omega]
  | j+2 =>
    by_cases hj : j+2 = h
    · subst h
      simp [low]
    · have hzero : e (j+2)=0 := by
        by_cases ht : j+2<h
        · exact hm j ht
        · exact fits_zero he (by omega)
      simp [low,hj,hzero]

lemma drop_low (hp : 1 < p) (hh : 2 ≤ h) (ha : Fits (h+1) a)
    (hl : toColex e < toColex a) (hA : energy p a+p^2 ≤ energy p e)
    (hm : ∀ j, j+2<h → e (j+2)=0) :
    ∃ f : Exp, toColex f < toColex e ∧
      energy p f+p^2=energy p e ∧ wt p f ≤ wt p e+p^2 := by
  have he := low_split hh (fits_colex ha hl) hm
  have htop : (h+1)*(p^h*e h) ≤ energy p a :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (top_le_colex ha hl))).trans (upper_charge ..)
  conv_rhs at hA => rw [he,energy_add,energy_single,low_A]
  have hg : p^2 ≤ e 0+2*(p*e 1) := by omega
  obtain ⟨u,v,hw,ht,hv⟩ := bottom_exchange hp hg
  refine ⟨low u v + Finsupp.single h (e h),?_,?_,?_⟩
  · conv_rhs => rw [he]
    exact add_lt_add_left (low_lt hw) (toColex (Finsupp.single h (e h)))
  · conv_rhs => rw [he,energy_add,low_A]
    rw [energy_add,low_A]
    omega
  · conv_rhs => rw [he,wt_add,low_wt]
    rw [wt_add,low_wt]
    omega

lemma drop_one (hp : 1 < p) (hh : 2 ≤ h) (hc : p^(h-3) ≤ 4) (ha : Fits (h+1) a)
    (hl : toColex e < toColex a) (hA : energy p a+p^2 ≤ energy p e) :
    ∃ f : Exp, toColex f < toColex e ∧
      energy p f+p^2=energy p e ∧ wt p f ≤ wt p e+p^2 := by
  by_cases hm : ∀ j, j+2<h → e (j+2)=0
  · exact drop_low hp hh ha hl hA hm
  push Not at hm
  obtain ⟨j,hj,hne⟩ := hm
  have hb : p^j ≤ p^(h-3) := Nat.pow_le_pow_right (by omega) (by omega)
  exact drop_middle hp (hb.trans hc) hne

theorem descend (hp : 1 < p) (hh : 2 ≤ h) (hc : p^(h-3) ≤ 4) (ha : Fits (h+1) a)
    (hl : toColex e < toColex a) (hA : energy p e = energy p a+p^2*t)
    (hw : wt p e+p^2*t ≤ wt p a) :
    Collision p a := by
  induction t generalizing e with
  | zero =>
    rw [mul_zero,add_zero] at hA hw
    exact ⟨e,hl,hw,hA⟩
  | succ t ih =>
    rw [Nat.mul_succ] at hA hw
    obtain ⟨f,hf,he,hu⟩ := drop_one hp hh hc ha hl (by omega)
    exact ih (hf.trans hl) (by omega) (by omega)

end ABCHeight.InverseWitt.Mixed.Exchange
