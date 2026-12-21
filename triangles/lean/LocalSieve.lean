import Mathlib

/-!
# Local test for three square classes on a primitive Pythagorean triple

All computations here and in the finite certificates use kernel
reduction. The test only uses the forward implication of Euler's criterion.
-/

namespace FourMarks

/-- A necessary condition for n to be a square modulo p. -/
def sq (p n : ℕ) : Bool := (n % p) ^ ((p-1)/2) % p ≤ 1

/-- Necessary for n to be d times a square. -/
def scaled (p d n : ℕ) : Bool := n % p == 0 || (d*n % p)^((p-1)/2) % p == 1

def compatible (p a b c : ℕ) : Bool :=
  (sq p (p-1) && scaled p a 1 && scaled p b 1 && scaled p c 2) ||
  (List.range p).any fun t =>
    sq p t && sq p (p+1-t) && scaled p a (1+t) && scaled p b (2+t) && scaled p c (1+2*t)

def screen (ps : List ℕ) (a b c : ℕ) : Bool :=
  ps.all fun p => compatible p a b c

def primesOdd : List ℕ := [5,7]
def primesEven : List ℕ := [5,7,11,13,17,73,83,97,193,241]

def oddOK (a b c : ℕ) : Bool :=
  a == 17 && b == 59 && c == 43 || !(screen primesOdd (2*a) b c)

def evenOK (a b c : ℕ) : Bool :=
  a == 313 && b == 241 && c == 457 || decide (IsSquare a) ||
  decide (IsSquare b) || decide (IsSquare c) ||
  !(screen primesEven a (2*b) c)

/-- Enumerate exactly the progression terms lo+24i up to hi, apart
from one harmless extra term when hi < lo. -/
def terms (lo hi : ℕ) := ((List.range ((hi-lo)/24+1)).map fun i => lo+24*i)

def rows (f : ℕ → ℕ → ℕ → Bool) (bound b₀ c₀ a : ℕ) : Bool :=
  (terms b₀ (bound / (a*c₀))).all fun b =>
    (terms c₀ (bound / (a*b))).all fun c =>
      decide (bound < a*b*c) || f a b c

variable {p a b c n : ℕ}

private theorem euler (hp : p.Prime) (ho : 2 < p)
    (h : IsSquare (n:ZMod p)) (hn : (n:ZMod p) ≠ 0) :
    (n%p)^((p-1)/2) % p = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp h
  have hr0 : r ≠ 0 := by intro e; exact hn (by rw [hr,e]; norm_num)
  have he : 2*((p-1)/2)=p-1 := by have := hp.eq_two_or_odd; omega
  rw [← Nat.pow_mod,← ZMod.val_natCast,Nat.cast_pow,hr,← pow_mul,he,
    ZMod.pow_card_sub_one_eq_one hr0,ZMod.val_one]

private theorem sq_true (hp : p.Prime) (ho : 2 < p)
    (h : IsSquare (n:ZMod p)) : sq p n = true := by
  unfold sq
  apply decide_eq_true
  by_cases hn : (n:ZMod p) = 0
  · have he : n%p=0 := by rw [← ZMod.val_natCast,hn,ZMod.val_zero]
    rw [he,zero_pow (by omega : (p-1)/2 ≠ 0)]
    simp
  · exact (euler hp ho h hn).le

private theorem scaled_true (hp : p.Prime) (ho : 2 < p)
    {r : ZMod p} (h : (n:ZMod p) = a*r^2) : scaled p a n = true := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold scaled
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  by_cases hn : (n:ZMod p) = 0
  · left
    rw [← ZMod.val_natCast,hn,ZMod.val_zero]
  · right
    have ha : (a:ZMod p) ≠ 0 := by intro e; exact hn (by rw [h,e,zero_mul])
    apply euler hp ho
    · exact (isSquare_iff_exists_sq _).mpr ⟨(a:ZMod p)*r,by rw [Nat.cast_mul,h]; ring⟩
    · rw [Nat.cast_mul]
      exact mul_ne_zero ha hn

structure Classes (X Y a b c : ℕ) : Prop where
  left : ∃ r : ℕ, X^2+Y^2 = a*r^2
  mid : ∃ r : ℕ, 2*X^2+Y^2 = b*r^2
  right : ∃ r : ℕ, X^2+2*Y^2 = c*r^2

private theorem normalized (hp : p.Prime) (ho : 2 < p) [Fact p.Prime]
    {x y z u v w : ZMod p} (h : y^2+z^2=x^2) (hxy : x≠0 ∨ y≠0)
    (hl : x^2+y^2 = a*u^2) (hm : 2*x^2+y^2 = b*v^2) (hr : x^2+2*y^2 = c*w^2) :
    compatible p a b c = true := by
  unfold compatible
  rw [Bool.or_eq_true]
  by_cases hx : x = 0
  · left
    have hy := hxy.resolve_left (not_not.mpr hx)
    subst x
    simp only [zero_pow (by decide : 2≠0),zero_add,mul_zero] at h hl hm hr
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨sq_true hp ho ?_,scaled_true hp ho (r := u/y) ?_⟩,
      scaled_true hp ho (r := v/y) ?_⟩,scaled_true hp ho (r := w/y) ?_⟩
    · apply (isSquare_iff_exists_sq _).mpr
      refine ⟨z/y,?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,Nat.cast_one]
      field_simp
      linear_combination -h
    · rw [Nat.cast_one]
      field_simp
      exact hl
    · rw [Nat.cast_one]
      field_simp
      exact hm
    · push_cast
      field_simp
      exact hr
  · right
    let t := ((y/x)^2).val
    have ht : t < p := ZMod.val_lt _
    have ht' : (t:ZMod p) = (y/x)^2 := ZMod.natCast_zmod_val _
    apply List.any_eq_true.mpr
    refine ⟨t,List.mem_range.mpr ht,?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨sq_true hp ho ((isSquare_iff_exists_sq _).mpr ⟨_,ht'⟩),sq_true hp ho ?_⟩,
      scaled_true hp ho (r := u/x) ?_⟩,scaled_true hp ho (r := v/x) ?_⟩,
      scaled_true hp ho (r := w/x) ?_⟩
    · apply (isSquare_iff_exists_sq _).mpr
      refine ⟨z/x,?_⟩
      rw [Nat.cast_sub (by omega : t ≤ p+1),Nat.cast_add,ZMod.natCast_self,Nat.cast_one,ht']
      field_simp
      linear_combination -h
    · rw [Nat.cast_add,Nat.cast_one,ht']
      field_simp
      exact hl
    · rw [Nat.cast_add,ht']
      push_cast
      field_simp
      exact hm
    · rw [Nat.cast_add,Nat.cast_mul,ht']
      push_cast
      field_simp
      exact hr

variable {X Y Z : ℕ}

theorem Classes.local_test (h : Classes X Y a b c) (he : Y^2+Z^2=X^2)
    (hc : X.Coprime Y) (hp : p.Prime) (ho : 2 < p) :
    compatible p a b c = true := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := h.left
  obtain ⟨v,hv⟩ := h.mid
  obtain ⟨w,hw⟩ := h.right
  have cast {l r : ℕ} (e : l = r) : (l:ZMod p) = (r:ZMod p) := congrArg _ e
  apply normalized hp ho (x := X) (y := Y) (z := Z) (u := u) (v := v) (w := w)
  · simpa only [Nat.cast_add,Nat.cast_pow] using cast he
  · by_contra! hbad
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff ..).mp hbad.1)
      ((ZMod.natCast_eq_zero_iff ..).mp hbad.2) hc
  · simpa using cast hu
  · simpa using cast hv
  · simpa using cast hw

theorem Classes.test (h : Classes X Y a b c) (he : Y^2+Z^2=X^2)
    (hc : X.Coprime Y) (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime ∧ 2 < p) :
    screen ps a b c = true :=
  List.all_eq_true.mpr (fun p h₁ => h.local_test he hc (hp p h₁).1 (hp p h₁).2)

private theorem term {lo hi n : ℕ} (h : lo ≤ n) (hmod : n%24=lo%24) (hhi : n ≤ hi) :
    n ∈ terms lo hi := by
  apply List.mem_map.mpr
  exact ⟨(n-lo)/24,List.mem_range.mpr (by omega),by omega⟩

theorem from_table {f : ℕ → ℕ → ℕ → Bool} {a₀ b₀ c₀ bound : ℕ}
    (test : (terms a₀ (bound/(b₀*c₀))).all (rows f bound b₀ c₀) = true)
    (hp : 0 < a₀) (hq : 0 < b₀) (hr : 0 < c₀)
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c)
    (ma : a%24=a₀%24) (mb : b%24=b₀%24) (mc : c%24=c₀%24)
    (h : a*b*c ≤ bound) : f a b c = true := by
  have h₁ : a ≤ bound/(b₀*c₀) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hc).trans h
  have ap := lt_of_lt_of_le hp ha
  have bp := lt_of_lt_of_le hq hb
  have h₂ : b ≤ bound/(a*c₀) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← mul_assoc,mul_comm b a]
    exact (Nat.mul_le_mul_left _ hc).trans h
  have h₃ : c ≤ bound/(a*b) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have t₁ := List.all_eq_true.mp test a (term ha ma h₁)
  unfold rows at t₁
  have t₂ := List.all_eq_true.mp t₁ b (term hb mb h₂)
  have t₃ := List.all_eq_true.mp t₂ c (term hc mc h₃)
  simpa only [decide_eq_false (not_lt.mpr h), Bool.false_or] using t₃

end FourMarks

#print axioms FourMarks.Classes.local_test
#print axioms FourMarks.Classes.test
#print axioms FourMarks.from_table
