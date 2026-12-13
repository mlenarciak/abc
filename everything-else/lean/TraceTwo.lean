import QuarticForm

namespace ABCFanout.TraceTwo
open UniqueFactorizationMonoid

section Algebra
variable {K : Type*} [Field K] [CharZero K]

/-- The abscissa given by the tangent-and-chord formula at a nontorsion ordinate. -/
theorem duplicate {x y : K} (ec : y^2=x^3-x) (hy : y≠0) :
    ((3*x^2-1)/(2*y))^2-2*x = (x^2+1)^2/(4*x*(x^2-1)) := by
  rw [show 4*x*(x^2-1)=4*y^2 by linear_combination -4*ec]
  field_simp [hy]
  linear_combination -32*x*ec

omit [CharZero K] in
theorem trace_quadratic {x y e : K} (ec : y^2=x^3-x) (he : e^3=e) (hx : x≠e) :
    let u := y/(x-e)
    let z := x-e
    z^2-(u^2-3*e)*z+(3*e^2-1)=0 := by
  dsimp only
  field_simp [sub_ne_zero.mpr hx]
  linear_combination -ec - he

omit [CharZero K] in
theorem discriminant {z u e : K} (quad : z^2-(u^2-3*e)*z+(3*e^2-1)=0) :
    (2*z-(u^2-3*e))^2=u^4-6*e*u^2+4-3*e^2 := by linear_combination 4*quad

omit [CharZero K] in
theorem quartic_factors (u : K) :
    u^4+4=(u^2-2*u+2)*(u^2+2*u+2) := by ring

end Algebra

/-- All common prime factors of the raw projective duplication coordinates lie over 2. -/
theorem common_prime {a b p : ℕ} (cp : a.Coprime b) (hp : p.Prime)
    (num : p ∣ (a^2+b^2)^2) (den : p ∣ 4*a*b*(a-b)*(a+b)) (le : b≤a) : p=2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_of_dvd_pow num)
  have k := (ZMod.natCast_eq_zero_iff _ _).mpr den
  push_cast [Nat.cast_sub le] at h k
  by_contra n
  have two : (2:ZMod p)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using z)
    exact n (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hp.ne_one)
  have four : (4:ZMod p)≠0 := by rw [show (4:ZMod p)=2*2 by norm_num]; exact mul_ne_zero two two
  have az : (a:ZMod p)≠0 := by
    intro z
    have bz : (b:ZMod p)=0 := by simpa [z] using h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(ZMod.natCast_eq_zero_iff _ _).mp z,
      (ZMod.natCast_eq_zero_iff _ _).mp bz⟩) cp
  have bz : (b:ZMod p)≠0 := by
    intro z
    exact az (by simpa [z] using h)
  simp only [mul_eq_zero,sub_eq_zero] at k
  rcases k with (((bad|bad)|bad)|eq)|eq
  · exact four bad
  · exact az bad
  · exact bz bad
  · rw [eq,←two_mul] at h
    exact (mul_ne_zero two (pow_ne_zero _ bz)) h
  · have eq' : (a:ZMod p)= -b := eq_neg_of_add_eq_zero_left eq
    rw [eq',neg_sq,←two_mul] at h
    exact (mul_ne_zero two (pow_ne_zero _ bz)) h

def four (a b : ℕ) := a*b*(a-b)*(a+b)

theorem radical_four {a b : ℕ} (hb : 0<b) (h : b<a) :
    radical (QuarticForm.fourPoint a b)=radical (four a b) := by
  have ha : 0<a := hb.trans h
  have p : 0<(a-b)*(a+b) := Nat.mul_pos (Nat.sub_pos_of_lt h) (by omega)
  have ab : 0<a*b := by positivity
  have e : QuarticForm.fourPoint a b = (a*b)^2*((a-b)*(a+b)) := by
    unfold QuarticForm.fourPoint; ring
  rw [e,show four a b = a*b*((a-b)*(a+b)) by unfold four; ring]
  apply radical_eq_iff_primeFactors_eq.mpr
  rw [primeFactors_mul_eq_union (pow_ne_zero _ ab.ne') p.ne',
    primeFactors_mul_eq_union ab.ne' p.ne',primeFactors_pow _ (by decide : 2≠0)]

def FourMarkABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ a b : ℕ, 0<b → b<a → a.Coprime b →
    (a:ℝ)^2 ≤ K*((radical (four a b):ℕ):ℝ)^(1+ε)

theorem integerABC_iff_fourMarks : Iut.ClassicalABCInt ↔ FourMarkABC := by
  rw [←Iut.classicalABC_iff_int,QuarticForm.classicalABC_iff_fourPoint]
  constructor <;> intro H ε he <;> obtain ⟨K,hK⟩ := H ε he <;>
    refine ⟨K,fun a b hb h cp => ?_⟩ <;> simpa only [radical_four hb h] using hK a b hb h cp

def signedFour (a b : ℤ) := a*b*(a-b)*(a+b)

theorem signedFour_abs {a b : ℤ} (le : b.natAbs≤a.natAbs) :
    (signedFour a b).natAbs=four a.natAbs b.natAbs := by
  have sq (x:ℤ) : x^2=((x.natAbs^2:ℕ):ℤ) := by
    obtain k|k := Int.natAbs_eq x <;> conv_lhs => rw [k]
    all_goals (push_cast; ring)
  rw [show signedFour a b=a*b*(a^2-b^2) by unfold signedFour; ring,
    Int.natAbs_mul,Int.natAbs_mul,sq a,sq b,Int.natAbs_natCast_sub_natCast_of_ge (Nat.pow_le_pow_left le 2),
    Nat.sq_sub_sq]
  unfold four; ring

def SignedFourABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ a b : ℤ, a≠0 → b≠0 → a.natAbs≠b.natAbs → IsCoprime a b →
    ((max a.natAbs b.natAbs : ℕ):ℝ)^2 ≤ K*((radical (signedFour a b).natAbs:ℕ):ℝ)^(1+ε)

theorem integerABC_iff_signedFourMarks : Iut.ClassicalABCInt ↔ SignedFourABC := by
  rw [integerABC_iff_fourMarks]
  constructor
  · intro H ε he
    obtain ⟨K,hK⟩ := H ε he
    refine ⟨K,fun a b ha hb hn cp => ?_⟩
    have hc := Int.isCoprime_iff_nat_coprime.mp cp
    rcases lt_or_gt_of_ne hn with h|h
    · rw [show signedFour a b= -signedFour b a by unfold signedFour; ring,Int.natAbs_neg,
        signedFour_abs h.le,max_eq_right h.le]
      exact hK _ _ (Int.natAbs_pos.mpr ha) h hc.symm
    · rw [signedFour_abs h.le,max_eq_left h.le]
      exact hK _ _ (Int.natAbs_pos.mpr hb) h hc
  · intro H ε he
    obtain ⟨K,hK⟩ := H ε he
    refine ⟨K,fun a b hb h cp => ?_⟩
    have ha := hb.trans h
    have key := hK (a:ℤ) (b:ℤ) (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')
      (by simpa using h.ne') (Int.isCoprime_iff_nat_coprime.mpr (by simpa using cp))
    rw [signedFour_abs (by simpa using h.le)] at key
    simpa [max_eq_left h.le] using key

/-- The integer coefficients of (3+2√2)^(n+1). -/
def pell : ℕ → ℕ × ℕ
  | 0 => (3,2)
  | n+1 => let (a,b) := pell n; (3*a+4*b,2*a+3*b)

theorem pell_properties (n : ℕ) :
    (pell n).1^2=2*(pell n).2^2+1 ∧ Even (pell n).2 ∧ n+2≤(pell n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨eq,⟨k,hk⟩,le⟩ := ih
    simp only [pell]
    constructor
    · nlinarith only [eq]
    constructor
    · exact ⟨(pell n).1+3*k,by omega⟩
    · omega

theorem nonsquare_radicand {b : ℕ} (hb : 0<b) : ¬IsSquare (b^2+1) := by
  rintro ⟨k,e⟩
  rcases le_or_gt k b with l|l
  · nlinarith only [e,Nat.pow_le_pow_left l 2]
  · nlinarith only [e,Nat.pow_le_pow_left (show b+1≤k by omega) 2,hb]

theorem pell_curve {K : Type*} [Field K] {a b s : K}
    (h : a^2=2*b^2+1) (hs : s^2=b^2+1) :
    (2*a*b*s)^2=(a^2)^3-a^2 := by
  rw [show (2*a*b*s)^2=4*a^2*b^2*s^2 by ring,h,hs]
  ring

#print axioms pell_properties
#print axioms nonsquare_radicand
#print axioms pell_curve
#print axioms integerABC_iff_signedFourMarks
#print axioms duplicate
#print axioms trace_quadratic
#print axioms discriminant
#print axioms quartic_factors
#print axioms common_prime
#print axioms integerABC_iff_fourMarks
end ABCFanout.TraceTwo
