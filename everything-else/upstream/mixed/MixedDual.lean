module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push

/-! A dual description of simultaneous potentials on an order ideal of monomials. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed

open MvPolynomial
variable {I J K M : Type} [Field K]

abbrev Mon (I : Type) := I →₀ ℕ
abbrev Vec (I K : Type) := Mon I → K
abbrev Poly (I K : Type) [Field K] := MvPolynomial I K
def wt (w : I → ℕ) : Mon I →+ ℕ := Finsupp.weight w

@[simp] theorem wt_single (w : I → ℕ) (i : I) (b : ℕ) :
    wt w (Finsupp.single i b) = b * w i := by
  simp [wt, Finsupp.weight_single]

def extend [AddCommMonoid M] [Module K M] (v : Vec I M) : Poly I K →ₗ[K] M where
  toFun p := Finsupp.linearCombination K v p.coeff
  map_add' _ _ := map_add (Finsupp.linearCombination K v) _ _
  map_smul' _ _ := map_smul (Finsupp.linearCombination K v) _ _

@[simp] theorem extend_monomial [AddCommMonoid M] [Module K M] (v : Vec I M)
    (d : Mon I) (c : K) :
    extend v (monomial d c) = c • v d := by
  change Finsupp.linearCombination K v (.single d c) = _
  rw [Finsupp.linearCombination_single]

theorem extend_sum [AddCommMonoid M] [Module K M] (v : Vec I M) (p : Poly I K) :
    extend v p = ∑ m ∈ p.support, p.coeff m • v m := by
  conv => lhs; rw [p.as_sum]
  simp only [map_sum, extend_monomial]

theorem agree [AddCommMonoid M] [Module K M] {f g : Poly I K →ₗ[K] M}
    (h : ∀ m : Mon I, f (monomial m 1) = g (monomial m 1)) : f = g := by
  apply LinearMap.ext
  intro p
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have eh : monomial m (p.coeff m) = p.coeff m • monomial m 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [eh, map_smul, map_smul, h]

def act (A : Poly I K) (v : Vec I K) : Vec I K :=
  fun d => extend v (monomial d 1 * A)

theorem extend_act (A : Poly I K) (v : Vec I K) (p : Poly I K) :
    extend (act A v) p = extend v (p * A) := by
  suffices hh : extend (act A v) = (extend v).comp (LinearMap.mulRight K A) by
    exact DFunLike.congr_fun hh p
  apply agree
  intro m
  rw [extend_monomial, one_smul]
  rfl

theorem act_monomial (d : Mon I) (c : K) (v : Vec I K) (m : Mon I) :
    act (monomial d c) v m = c * v (m + d) := by
  simp only [act, monomial_mul_monomial, one_mul, extend_monomial, smul_eq_mul]

theorem act_sum (A : Poly I K) (v : Vec I K) (m : Mon I) :
    act A v m = ∑ d ∈ A.support, A.coeff d * v (m + d) := by
  conv => lhs; rw [A.as_sum]
  simp only [act, Finset.mul_sum, map_sum, monomial_mul_monomial, one_mul, extend_monomial, smul_eq_mul]

theorem act_source {A : Poly I K} {v : Vec I K} {m : Mon I}
    (hne : act A v m ≠ 0) : ∃ d ∈ A.support, v (m + d) ≠ 0 := by
  by_contra! h
  apply hne
  rw [act_sum]
  exact Finset.sum_eq_zero fun d hd => by rw [h d hd, mul_zero]

@[simp] theorem act_one (v : Vec I K) : act 1 v = v := by
  funext m
  simp [act]

@[simp] theorem act_zero (A : Poly I K) : act A 0 = 0 := by
  funext m
  simp [act_sum]

theorem act_mul (A B : Poly I K) (v : Vec I K) :
    act (A * B) v = act A (act B v) := by
  funext m
  unfold act
  rw [← mul_assoc, ← extend_act]
  rfl

theorem act_comm (A B : Poly I K) (v : Vec I K) :
    act A (act B v) = act B (act A v) := by
  rw [← act_mul, mul_comm, act_mul]

theorem act_add (A : Poly I K) (v w : Vec I K) :
    act A (v + w) = act A v + act A w := by
  funext m
  simp only [act_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem act_sub (A : Poly I K) (v w : Vec I K) :
    act A (v - w) = act A v - act A w := by
  funext m
  simp only [act_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem act_addPoly (A B : Poly I K) (v : Vec I K) :
    act (A + B) v = act A v + act B v := by
  funext m
  simp [act, mul_add]

theorem act_subPoly (A B : Poly I K) (v : Vec I K) :
    act (A - B) v = act A v - act B v := by
  funext m
  simp [act, mul_sub]

def Lower (safe : Mon I → Prop) : Prop := ∀ m d, safe (m + d) → safe m

def Layer (safe : Mon I → Prop) (w : I → ℕ) (offset d : ℕ) (v : Vec I K) : Prop :=
  ∀ m, v m ≠ 0 → safe m ∧ wt w m + offset = d

def CurlFree (E : J → Poly I K) (y : J → Vec I K) : Prop :=
  ∀ a b, act (E a) (y b) = act (E b) (y a)

def Potentials (safe : Mon I → Prop) (w : I → ℕ) (W : J → ℕ)
    (E : J → Poly I K) (D : ℕ) : Prop :=
  ∀ d ≤ D, ∀ y : J → Vec I K, (∀ a, Layer safe w (W a) d (y a)) →
    CurlFree E y → ∃ v, Layer safe w 0 d v ∧ ∀ a, act (E a) v = y a

variable {safe : Mon I → Prop} {w : I → ℕ} {a b d : ℕ}

theorem Layer.add {v z : Vec I K} (hv : Layer safe w a d v) (hz : Layer safe w a d z) :
    Layer safe w a d (v + z) := by
  intro m hm
  by_cases h : v m = 0
  · exact hz m (by simpa [h] using hm)
  · exact hv m h

theorem Layer.sub {v z : Vec I K} (hv : Layer safe w a d v) (hz : Layer safe w a d z) :
    Layer safe w a d (v - z) := by
  intro m hm
  by_cases h : v m = 0
  · exact hz m (by simpa [h] using hm)
  · exact hv m h

theorem Layer.zero : Layer safe w a d (0 : Vec I K) := by
  intro m hm
  exact False.elim (hm rfl)

theorem Layer.act {v : Vec I K} (hv : Layer safe w a d v) (hs : Lower safe)
    {A : Poly I K} (hA : IsWeightedHomogeneous w A b) : Layer safe w (b+a) d (act A v) := by
  intro m hm
  obtain ⟨z, hz, hvz⟩ := act_source hm
  obtain ⟨h1,h2⟩ := hv _ hvz
  have hw : wt w z = b := hA (mem_support_iff.mp hz)
  rw [map_add, hw, add_assoc] at h2
  exact ⟨hs m z h1, h2⟩

end ABCHeight.Mixed
