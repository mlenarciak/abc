import Mathlib

/-!
The obstruction for two residual multiplication operators. The main
argument stays within the polynomial ring, using the determinant of
the low and high multiplication blocks and the derivative identity
for a single carry.
-/

namespace ABCHeight.Cauchy.Residual

open Polynomial

variable {K : Type*} [Field K]

/-- Low multiplication block in the common monomial basis. -/
noncomputable def low (p : ℕ) (f h : K[X]) : K[X] := f * h %ₘ X^p

/-- High multiplication block in the same basis. -/
noncomputable def high (p : ℕ) (f h : K[X]) : K[X] := f * h /ₘ X^p

lemma split (p : ℕ) (f h : K[X]) :
    low p f h + X^p * high p f h = f*h :=
  modByMonic_add_div _ _

lemma low_bound {p : ℕ} (hp : 0 < p) (f h : K[X]) : (low p f h).natDegree < p := by
  have hn : (X^p : K[X]) ≠ 1 := by
    intro he
    have := congrArg natDegree he
    simp at this
    omega
  have := natDegree_modByMonic_lt (f*h) (monic_X_pow p) hn
  simpa [low,natDegree_X_pow] using this

lemma split_det {p : ℕ} (hp : 0 < p) (f g h : K[X]) (hh : h.natDegree < p)
    (hc : low p f (high p g h) = high p g (low p f h)) :
    low p f h * low p g h = h * low p g (low p f h) ∧
    high p f h * high p g h = h * high p f (high p g h) := by
  have h₁ := split p f h
  have h₂ := split p g h
  have h₃ := split p f (high p g h)
  have h₄ := split p g (low p f h)
  rw [hc] at h₃
  have he : low p f h * low p g h - h * low p g (low p f h) =
      X^(2*p) * (high p f h * high p g h - h * high p f (high p g h)) := by
    rw [two_mul, pow_add]
    linear_combination
      low p f h * h₂ - X^p * high p g h * h₁ - h * h₄ + h * X^p * h₃
  have hzero : low p f h * low p g h - h * low p g (low p f h) = 0 := by
    by_contra hn
    have hu := natDegree_sub_le (low p f h * low p g h) (h * low p g (low p f h))
    have huf : (low p f h * low p g h).natDegree ≤
        (low p f h).natDegree + (low p g h).natDegree := natDegree_mul_le
    have hug : (h * low p g (low p f h)).natDegree ≤
        h.natDegree + (low p g (low p f h)).natDegree := natDegree_mul_le
    have ha := low_bound hp f h
    have hb := low_bound hp g h
    have hd := low_bound hp g (low p f h)
    have hl := natDegree_le_of_dvd
      (show X^(2*p) ∣ low p f h * low p g h - h * low p g (low p f h) from ⟨_,he⟩) hn
    rw [natDegree_X_pow] at hl
    omega
  rw [hzero] at he
  exact ⟨sub_eq_zero.mp hzero, sub_eq_zero.mp
    ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ X_ne_zero))⟩

noncomputable def wr (l h : K[X]) := derivative l*h - l*derivative h

lemma wr_prod (l r h t : K[X]) (hprod : l*r = h*t) :
    wr l h * wr r h = h^2 * (derivative l * derivative r - derivative h * derivative t) := by
  have hd := congrArg derivative hprod
  simp only [derivative_mul] at hd
  unfold wr
  linear_combination
    derivative h ^ 2 * hprod - h * derivative h * hd

noncomputable def test (a : K) (l h : K[X]) := (X - C a)*wr l h + C a*h^2



lemma test_ne_zero (p : ℕ) [CharP K p] (hp : 2 ≤ p) {a : K} (ha : a ≠ 0)
    (l h : K[X]) (hh : h ≠ 0) : test a l h ≠ 0 := by
  intro hz
  have hp1 : ((p-1 : ℕ) : K) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),CharP.cast_eq_zero K p]
    simp
  let V := l * h^(p-1)
  have he : derivative V = h^(p-2)*wr l h := by
    have hm : h^(p-1) = h^(p-2) * h := by
      conv_lhs => rw [show p-1 = p-2+1 by omega, pow_succ]
    unfold V wr
    rw [derivative_mul,derivative_pow,hp1,map_neg,map_one,hm,show p-1-1 = p-2 by omega]
    ring
  have hf : (X-C a)*derivative V = -(C a*h^p) := by
    rw [he,show h^p = h^(p-2)*h^2 by rw [← pow_add,show p-2+2=p by omega]]
    unfold test at hz
    linear_combination h^(p-2) * hz
  have hv : derivative V ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at hf
    exact (neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hh))) hf.symm
  have hd := congrArg natDegree hf
  rw [natDegree_mul (X_sub_C_ne_zero _) hv, natDegree_X_sub_C,
      natDegree_neg,natDegree_C_mul ha,natDegree_pow] at hd
  have hd' : ((derivative V).natDegree : K) + 1 = 0 := by
    rw [← Nat.cast_one,← Nat.cast_add, Nat.add_comm,hd,Nat.cast_mul,CharP.cast_eq_zero K p,
        zero_mul]
  have hn := leadingCoeff_ne_zero.mpr hv
  rw [← coeff_natDegree, coeff_derivative, hd', mul_zero] at hn
  exact hn rfl

lemma test_bound {n : ℕ} (hn : 0 < n) (a : K) (l h : K[X])
    (hl : l.natDegree ≤ n) (hh : h.natDegree ≤ n) :
    (test a l h).natDegree ≤ n + h.natDegree := by
  have h₁ : (derivative l * h).natDegree ≤ n-1 + h.natDegree := by
    exact natDegree_mul_le.trans (Nat.add_le_add_right ((natDegree_derivative_le l).trans
      (by omega)) _)
  have h₂ : (l * derivative h).natDegree ≤ n-1 + h.natDegree := by
    by_cases hz : h.natDegree = 0
    · have hdz : derivative h = 0 := by
        conv_lhs => rw [eq_C_of_natDegree_eq_zero hz,derivative_C]
      simp [hdz]
    · have hu : (l * derivative h).natDegree ≤ l.natDegree + (derivative h).natDegree :=
        natDegree_mul_le
      have := natDegree_derivative_le h
      omega
  have h₃ : (wr l h).natDegree ≤ n-1+h.natDegree :=
    (natDegree_sub_le _ _).trans (max_le h₁ h₂)
  apply natDegree_add_le_of_degree_le
  · apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_pow]
    omega


/-- The derivative congruence in a polynomial form suited to a single carry. -/
def IsCarry (p : ℕ) (a : K) (f : K[X]) : Prop :=
  (X-C a)*derivative f = C a*(X^(p-1)-1)

lemma test_factor (p : ℕ) [CharP K p] (hp : 0 < p) {a : K} {f : K[X]}
    (hf : IsCarry p a f) (h : K[X]) :
    test a (low p f h) h =
    X^(p-1) * (C a*h^2 - X*(X-C a)*wr (high p f h) h) := by
  have he := split p f h
  have hd := congrArg derivative he
  simp only [map_add, derivative_mul, derivative_X_pow, CharP.cast_eq_zero K p,
    map_zero,zero_mul,zero_add] at hd
  have hx : (X^p : K[X]) = X^(p-1)*X := by
    conv_lhs => rw [show p=p-1+1 by omega, pow_succ]
  rw [hx] at he hd
  unfold test wr
  unfold IsCarry at hf
  linear_combination
    (X-C a)*h*hd - (X-C a)*derivative h*he + h^2*hf

lemma test_prod_dvd (p : ℕ) [CharP K p] (hp : 0 < p) {a b : K} {f g : K[X]}
    (hf : IsCarry p a f) (hg : IsCarry p b g) (h t : K[X])
    (hu : high p f h * high p g h = h*t) :
    X^(2*(p-1)) * h^2 ∣ test a (low p f h) h * test b (low p g h) h := by
  rw [test_factor p hp hf,test_factor p hp hg]
  let r := high p f h
  let s := high p g h
  let A := X*(X-C a)
  let B := X*(X-C b)
  refine ⟨C a*C b*h^2 - C b*A*wr r h - C a*B*wr s h +
    A*B*(derivative r * derivative s - derivative h * derivative t), ?_⟩
  have ht := wr_prod r s h t hu
  rw [two_mul,pow_add]
  unfold r s A B
  unfold r s at ht
  linear_combination X^(p-1)*X^(p-1)*(X*(X-C a))*(X*(X-C b))*ht


/-- Every nonzero vector in the kernel of the low-high commutator on
polynomials of degree below p has degree exactly p-1. Thus this
commutator is injective on the first p-1 coordinates. -/
theorem kernel_leading (p : ℕ) [CharP K p] (hp : 3 ≤ p) {a b : K} {f g : K[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsCarry p a f) (hg : IsCarry p b g)
    (h : K[X]) (hne : h ≠ 0) (hh : h.natDegree < p)
    (hc : low p f (high p g h) = high p g (low p f h)) :
    h.natDegree = p-1 := by
  have hp0 : 0 < p := by omega
  by_contra hn
  have hh' : h.natDegree ≤ p-2 := by omega
  obtain ⟨hl,hu⟩ := split_det hp0 f g h hh hc
  have hfl := low_bound hp0 f h
  have hgl := low_bound hp0 g h
  have hsmall : (low p f h).natDegree ≤ p-2 ∨ (low p g h).natDegree ≤ p-2 := by
    by_contra! hbig
    have nf : low p f h ≠ 0 := by
      intro he
      simp [he] at hbig
    have ng : low p g h ≠ 0 := by
      intro he
      simp [he] at hbig
    have hd := congrArg natDegree hl
    rw [natDegree_mul nf ng] at hd
    have htu : (h * low p g (low p f h)).natDegree ≤
        h.natDegree + (low p g (low p f h)).natDegree := natDegree_mul_le
    have htl := low_bound hp0 g (low p f h)
    omega
  have hnf := test_ne_zero p (by omega) ha (low p f h) h hne
  have hng := test_ne_zero p (by omega) hb (low p g h) h hne
  have hs := natDegree_le_of_dvd (test_prod_dvd p hp0 hf hg h _ hu) (mul_ne_zero hnf hng)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hne),
      natDegree_X_pow,natDegree_pow,natDegree_mul hnf hng] at hs
  have ha' := test_bound (n := p-1) (by omega) a (low p f h) h (by omega) (by omega)
  have hb' := test_bound (n := p-1) (by omega) b (low p g h) h (by omega) (by omega)
  rcases hsmall with hsmall|hsmall
  · have := test_bound (n := p-2) (by omega) a (low p f h) h hsmall hh'
    omega
  · have := test_bound (n := p-2) (by omega) b (low p g h) h hsmall hh'
    omega


/-- The nonconstant carry plus an arbitrary second slot. -/
noncomputable def carry (p : ℕ) (a b : K) : K[X] :=
  C b + ∑ j ∈ Finset.range (p-1), C ((a⁻¹)^j / ((j+1 : ℕ) : K))*X^(j+1)

lemma carry_derivative (p : ℕ) [CharP K p] (a b : K) :
    derivative (carry p a b) = ∑ j ∈ Finset.range (p-1), (C (a⁻¹)*X)^j := by
  unfold carry
  rw [map_add, derivative_C, zero_add, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  have hn : ((j+1:ℕ):K) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by omega : 0 < j+1) ((CharP.cast_eq_zero_iff K p _).mp he)
    omega
  rw [derivative_C_mul_X_pow,div_mul_cancel₀ _ hn,Nat.add_sub_cancel,mul_pow,← map_pow]

lemma carry_spec (p : ℕ) [CharP K p] {a : K} (ha : a ≠ 0) (hp : a^(p-1) = 1) (b : K) :
    IsCarry p a (carry p a b) := by
  have hx : (X-C a : K[X]) = C a * (C (a⁻¹)*X - 1) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha,map_one,one_mul,mul_one]
  unfold IsCarry
  rw [carry_derivative,hx,mul_assoc,mul_geom_sum,mul_pow,← map_pow,inv_pow,hp,
    inv_one,map_one,one_mul]

lemma carry_bound (p : ℕ) (hp : 0 < p) (a b : K) : (carry p a b).natDegree < p := by
  have hsum : (∑ j ∈ Finset.range (p-1),
      C ((a⁻¹)^j / ((j+1 : ℕ) : K))*X^(j+1)).natDegree ≤ p-1 := by
    generalize he : Finset.range (p-1) = s
    have : s ⊆ Finset.range (p-1) := by rw [he]
    clear he
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans
        rw [natDegree_C,natDegree_X_pow]
        have hj' := Finset.mem_range.mp (this (Finset.mem_insert_self j s))
        omega
      · exact ih (fun i hi => this (Finset.mem_insert_of_mem hi))
  exact (natDegree_add_le_of_degree_le (by simp : (C b).natDegree ≤ p-1) hsum).trans_lt
    (by omega)

lemma high_bound {p : ℕ} (f h : K[X]) (hf : f.natDegree < p) (hh : h.natDegree < p) :
    (high p f h).natDegree < p := by
  unfold high
  rw [natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow]
  have hu : (f*h).natDegree ≤ f.natDegree + h.natDegree := natDegree_mul_le
  omega

lemma eq_blocks {p : ℕ} {a b c d : K[X]} (ha : a.natDegree < p) (hb : b.natDegree < p)
    (he : a + X^p*c = b + X^p*d) :
    a = b ∧ c = d := by
  have hs : a-b = X^p*(d-c) := by linear_combination he
  have hab : a-b = 0 := by
    by_contra hn
    have hu := natDegree_sub_le a b
    have hl := natDegree_le_of_dvd (show X^p ∣ a-b from ⟨_,hs⟩) hn
    rw [natDegree_X_pow] at hl
    omega
  rw [hab] at hs
  exact ⟨sub_eq_zero.mp hab, (sub_eq_zero.mp
    ((mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ X_ne_zero))).symm⟩

lemma product_blocks (p : ℕ) (f g h : K[X]) :
    low p f (low p g h) +
      X^p * ((high p f (low p g h) + low p f (high p g h)) + X^p*high p f (high p g h)) =
    f*g*h := by
  linear_combination
    split p f (low p g h) + X^p * split p f (high p g h) + f*split p g h


/-- Multiplication by f modulo X^p-z in the common residual monomial basis. -/
noncomputable def act (p : ℕ) (z : K) (f h : K[X]) : K[X] :=
  low p f h + z • high p f h

lemma act_comm (p : ℕ) (hp : 0 < p) (z w : K) (f g h : K[X])
    (hf : f.natDegree < p) (hg : g.natDegree < p) :
    act p z f (act p w g h) - act p w g (act p z f h) =
      C (w-z)*(low p f (high p g h) - high p g (low p f h)) := by
  have he := (product_blocks p f g h).trans
    ((congrArg (fun u => u*h) (mul_comm f g)).trans (product_blocks p g f h).symm)
  obtain ⟨hl,hr⟩ := eq_blocks (low_bound hp _ _) (low_bound hp _ _) he
  have hmid (u v : K[X]) (hu : u.natDegree < p) :
      (high p u (low p v h) + low p u (high p v h)).natDegree < p :=
    (natDegree_add_le _ _).trans_lt
      (max_lt (high_bound _ _ hu (low_bound hp _ _)) (low_bound hp _ _))
  obtain ⟨hm,hu⟩ := eq_blocks (hmid f g hf) (hmid g f hg) hr
  have hex (a b : K) (x y : K[X]) : act p a x (act p b y h) =
      low p x (low p y h) + C b * low p x (high p y h) +
        C a*(high p x (low p y h) + C b*high p x (high p y h)) := by
    unfold act
    simp only [low,high,mul_add,mul_smul_comm,add_modByMonic,add_divByMonic,
      smul_modByMonic,smul_divByMonic]
    simp only [smul_eq_C_mul,mul_add]
  rw [hex,hex,map_sub,hl,hu]
  linear_combination C z * hm

/-- Injectivity on polynomials of degree below p-1 for the commutator
of the actual two carry actions. This gives the rank lower bound p-1. -/
theorem comm_kernel {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {a b z w : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hzw : w ≠ z)
    (u v : ZMod p) (h : (ZMod p)[X]) (hh : h.natDegree < p-1)
    (he : act p z (carry p a u) (act p w (carry p b v) h) =
          act p w (carry p b v) (act p z (carry p a u) h)) :
    h = 0 := by
  have hp0 : 0 < p := by omega
  have ht := act_comm p hp0 z w (carry p a u) (carry p b v) h
    (carry_bound p hp0 a u) (carry_bound p hp0 b v)
  rw [he,sub_self] at ht
  have hc := sub_eq_zero.mp
    ((mul_eq_zero.mp ht.symm).resolve_left (C_ne_zero.mpr (sub_ne_zero.mpr hzw)))
  by_contra hn
  have hd := kernel_leading p hp ha hb
    (carry_spec p ha (ZMod.pow_card_sub_one_eq_one ha) u)
    (carry_spec p hb (ZMod.pow_card_sub_one_eq_one hb) v) h hn (by omega) hc
  omega


end ABCHeight.Cauchy.Residual

#print axioms ABCHeight.Cauchy.Residual.comm_kernel
