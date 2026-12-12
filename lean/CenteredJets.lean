import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite algebraic controls for the centered jet argument.

The main theorem proves the derivative order bound over an arbitrary
field with a family of derivations. Independence of the initial functions
over the common constants is expressed by the absence of a nonzero
constant relation. The proof uses a relation with minimal support.
The analytic and geometric applications remain outside this file.
-/

namespace CenteredJets

open Finset Module
variable {ι W K : Type*} [Field K] [Fintype ι]

private theorem stable_subspace (δ : W → Derivation ℤ K K)
    (S : Submodule K (ι → K))
    (hδ : ∀ w c, c ∈ S → (fun i => δ w (c i)) ∈ S)
    (hconst : ∀ c ∈ S, (∀ w i, δ w (c i) = 0) → c = 0) :
    S = ⊥ := by
  classical
  by_contra hne
  let supp (c : ι → K) := Finset.univ.filter (fun i => c i ≠ 0)
  have ex : ∃ n : ℕ, ∃ c ∈ S, c ≠ 0 ∧ (supp c).card = n := by
    obtain ⟨c, hc, hc'⟩ := S.ne_bot_iff.mp hne
    exact ⟨(supp c).card, c, hc, hc', rfl⟩
  obtain ⟨c,hc,hne',hcard⟩ := Nat.find_spec ex
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hne' (funext h)
  let d := (c i)⁻¹ • c
  have hd : d ∈ S := S.smul_mem _ hc
  have hdi : d i = 1 := by simp [d,hi]
  have hdz : d = 0 := by
    apply hconst d hd
    intro w j
    let e : ι → K := fun a => δ w (d a)
    by_contra hj
    have he : e ∈ S := hδ w d hd
    have hne'' : e ≠ 0 := fun h => hj (congrFun h j)
    have hlt : supp e ⊂ supp c := by
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        intro h
        exact ha (by simp [e,d,h])
      · intro h
        have hmem := h (show i ∈ supp c by simp [supp,hi])
        simp [supp,e,hdi] at hmem
    have hmin : Nat.find ex ≤ (supp e).card :=
      Nat.find_min' ex ⟨e,he,hne'',rfl⟩
    exact Nat.not_lt_of_ge hmin (hcard ▸ Finset.card_lt_card hlt)
  exact one_ne_zero (hdi.symm.trans (congrFun hdz i))

/-- A list of directions specifies iterated derivatives without
requiring the derivations to commute. -/
noncomputable def jets (δ : W → Derivation ℤ K K) (f : ι → K) :
    List W → (ι → K)
  | [] => f
  | w :: l => fun i => δ w (jets δ f l i)

private def kernelAt (δ : W → Derivation ℤ K K) (f : ι → K) (d : ℕ) :
    Submodule K (ι → K) where
  carrier := {c | ∀ l : List W, l.length ≤ d → ∑ i, c i * jets δ f l i = 0}
  zero_mem' := by
    intro l _
    simp
  add_mem' := by
    intro x y hx hy l hl
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hx l hl, hy l hl, zero_add]
  smul_mem' := by
    intro a x hx l hl
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx l hl, mul_zero]

private theorem diff_kernel (δ : W → Derivation ℤ K K) (f : ι → K)
    (w : W) {d : ℕ} (c : ι → K) (hc : c ∈ kernelAt δ f (d+1)) :
    (fun i => δ w (c i)) ∈ kernelAt δ f d := by
  intro l hl
  have h := congrArg (δ w) (hc l (by omega))
  have h₂ : ∑ i, c i * δ w (jets δ f l i) = 0 :=
    hc (w :: l) (by simp [hl])
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    h₂, zero_add, map_zero] at h
  simpa only [mul_comm] using h

/-- Generic Taylor rank over a field with derivations. If a family
has no nonzero linear relation with constant coefficients, then
the jets of orders strictly below its cardinality separate all
linear combinations with arbitrary coefficients. -/
theorem derivative_rank (δ : W → Derivation ℤ K K) (f : ι → K)
    (hind : ∀ c : ι → K, (∀ w i, δ w (c i) = 0) →
      ∑ i, c i * f i = 0 → c = 0)
    (c : ι → K)
    (hc : ∀ l : List W, l.length < Fintype.card ι →
      ∑ i, c i * jets δ f l i = 0) :
    c = 0 := by
  classical
  by_cases hempty : IsEmpty ι
  · exact funext fun i => isEmptyElim i
  have hn : Nonempty ι := not_isEmpty_iff.mp hempty
  let J := kernelAt δ f
  have anti : Antitone J := by
    intro d e h c hc l hl
    exact hc l (le_trans hl h)
  have hcst : ∀ d, ∀ b ∈ J d, (∀ w i, δ w (b i) = 0) → b = 0 := by
    intro d b hb h
    exact hind b h (hb [] (Nat.zero_le _))
  have htop : J 0 < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have one : (1 : ι → K) ∈ J 0 := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero (hcst 0 1 one (by intro w i; simp))
  have hdim : ∀ d, finrank K (J d) ≤ Fintype.card ι - (d+1) := by
    intro d
    induction d with
    | zero =>
      have h := Submodule.finrank_lt_finrank_of_lt htop
      rw [finrank_top, finrank_pi] at h
      omega
    | succ d ih =>
      by_cases h : J (d+1) = J d
      · have hb : J d = ⊥ := stable_subspace δ (J d)
          (fun w b hbc => diff_kernel δ f w b (by change b ∈ J (d+1); rwa [h])) (hcst d)
        rw [h, hb, finrank_bot]
        exact Nat.zero_le _
      · have hlt : J (d+1) < J d := lt_of_le_of_ne (anti (Nat.le_succ d)) h
        have hle := Submodule.finrank_lt_finrank_of_lt hlt
        omega
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hzero : J (Fintype.card ι - 1) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have h := hdim (Fintype.card ι - 1)
    omega
  have hmem : c ∈ J (Fintype.card ι - 1) := by
    intro l hl
    exact hc l (by omega)
  rwa [hzero, Submodule.mem_bot] at hmem

section Formulas

variable {R : Type*} [CommRing R]

/-- The first differential in the center, in the quotient by terms
of order at least r. The arguments α and β represent the two
logarithmic differential components. -/
theorem first_center (u v l dl α β : R)
    (h : v = 1 - l + l * u)
    (hd : -β * v = -dl + dl * u - l * α * u) :
    (dl + l * (β - α)) * u = dl - (1-l) * β ∧
    (dl + l * (β - α)) * v =
      (1-l) * (dl + l * (β - α)) + l * (dl - (1-l) * β) := by
  have he : (dl + l * (β - α)) * u = dl - (1-l) * β := by
    calc
      _ = dl - (1-l) * β + ((-dl + dl * u - l * α * u) - (-β * v)) := by
        rw [h]; ring
      _ = _ := by rw [← hd]; ring
  refine ⟨he, ?_⟩
  rw [h, ← he]
  ring

/-- After one more differentiation the exponential is eliminated.
This equality is used modulo terms of order at least r-1. -/
theorem second_center (A B dA dB w E : R)
    (h : A * E = B) (hd : dA * E - A * w * E = dB) :
    A * dB - B * dA + A * B * w = 0 := by
  rw [← h, ← hd]
  ring

/-- The two Taylor rows need only be independent after reduction.
A minor annihilating the same nonzero linear combination is zero. -/
theorem minor_test (x y a b c d : K)
    (hx : x ≠ 0) (h₁ : x*a+y*b=0) (h₂ : x*c+y*d=0) :
    a*d-b*c=0 := by
  apply (mul_eq_zero.mp (show x * (a*d-b*c) = 0 from ?_)).resolve_left hx
  calc
    _ = d*(x*a+y*b) - b*(x*c+y*d) := by ring
    _ = 0 := by rw [h₁,h₂]; ring

/-- In characteristic zero or after reduction, equal entries survive
when the two monomial values sum to one. -/
theorem equal_columns (x y a : R) (h : x+y=1) :
    x*a+y*a=a := by rw [← add_mul, h, one_mul]

/-- The slope is constant if both first and second derivatives are
proportional with the same slope and one first derivative is nonzero. -/
theorem slope (du ddu ddv θ dθ : K)
    (h : ddv = dθ * du + θ * ddu)
    (h₂ : ddv = θ * ddu) (h₁ : du ≠ 0) : dθ = 0 := by
  rw [h] at h₂
  exact (mul_eq_zero.mp (add_eq_right.mp h₂)).resolve_right h₁

end Formulas


/-- Weighted monomial boxes. Weights here are positive integers,
as may be achieved by rounding logarithmic bounds upwards. -/
theorem weighted_box (s T : ℕ) (hs : 0 < s) (hι : Fintype.card ι = s)
    (L : ι → ℕ) (hL : ∀ i, 0 < L i) :
    T ^ s ≤ (∏ i, (T / (s * L i) + 1)) * (s ^ s * ∏ i, L i) := by
  calc
    T ^ s = ∏ _i : ι, T := by simp [hι]
    _ ≤ ∏ i, (T / (s * L i) + 1) * (s * L i) := by
      apply Finset.prod_le_prod'
      intro i _
      exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hs (hL i))).mp
        (Nat.lt_succ_self _))
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hι]

/-- The determinant rank margin for every possible free dimension.
P is the product of the free weights and M the box cardinality. -/
theorem rank_margin (s n r T M P : ℕ) (hs : 0 < s) (hsn : s ≤ n)
    (hr : 0 < r) (hP : 0 < P)
    (hT : r * (64 * n)^n * P ≤ T)
    (hM : T^s ≤ M * (s^s * P)) :
    4 * (r * (17*T)^(s-1)) < M := by
  have ha : 4 * 17^(s-1) * s^s < (64*n)^n := by
    calc
      _ < 17^(s-1)*17*s^s := Nat.mul_lt_mul_of_pos_right (by
        rw [mul_comm _ 17]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)) (by positivity)
      _ = (17*s)^s := by rw [← pow_succ, Nat.sub_add_cancel hs, mul_pow]
      _ ≤ (64*n)^s := Nat.pow_le_pow_left (by omega) _
      _ ≤ (64*n)^n := Nat.pow_le_pow_right (by omega) hsn
  have hn : 0 < n := hs.trans_le hsn
  have hpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hstep : 4 * r * 17^(s-1) * s^s * P < T := by
    calc
      _ = r * (4 * 17^(s-1) * s^s) * P := by ring
      _ < r * (64*n)^n * P :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ha hr) hP
      _ ≤ T := hT
  by_contra! h
  have hbad : T^s < T^s := calc
    _ ≤ M * (s^s * P) := hM
    _ ≤ 4 * (r * (17*T)^(s-1)) * (s^s * P) := Nat.mul_le_mul_right _ h
    _ = T^(s-1) * (4 * r * 17^(s-1) * s^s * P) := by rw [mul_pow]; ring
    _ < T^(s-1)*T := Nat.mul_lt_mul_of_pos_left hstep (by positivity)
    _ = T^s := by rw [← pow_succ, Nat.sub_add_cancel hs]
  exact (Nat.lt_irrefl _) hbad

/-- Let a/c and b/c be a positive solution of the unit equation. Moving
the two coordinates by p/q and w/z yields another solution. If the
multipliers differ, c is at most the product of their naive heights. -/
theorem height_separation (a b c p q w z : ℕ)
    (hcop : Nat.Coprime a b) (hs : a + b = c)
    (hmove : a * (p * z) + b * (w * q) = c * (q * z))
    (hne : p * z ≠ w * q) :
    c ≤ max p q * max w z := by
  have hc : Nat.Coprime c a := by
    rw [← hs, Nat.add_comm, Nat.coprime_add_self_left]
    exact hcop.symm
  have he : a * (p * z) + b * (w * q) ≡ a * (w * q) + b * (w * q) [MOD c] := by
    rw [hmove, ← Nat.add_mul, hs]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right c _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right c _)).symm
  have hm : p * z ≡ w * q [MOD c] :=
    Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ he)
  have hu : p * z ≤ max p q * max w z := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  have hv : w * q ≤ max p q * max w z := by
    rw [Nat.mul_comm w]
    exact Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hm.add_le_of_lt h
    omega
  · have := hm.symm.add_le_of_lt h
    omega

/-- Two ratios are recovered from the slope at two points of an
affine line. The conclusion clears the denominators. -/
theorem recover_ratios (A B f g f' g' k k' : K)
    (hA : A ≠ 0) (hg : g = A*f + B) (hg' : g' = A*f' + B)
    (hk : k*g = A*f) (hk' : k'*g' = A*f') :
    g*(1-k) = g'*(1-k') ∧ f*k'*(1-k) = f'*k*(1-k') := by
  have h : g*(1-k) = g'*(1-k') := by
    rw [mul_sub, mul_sub, mul_comm g k, mul_comm g' k', hk, hk', hg, hg']
    ring
  refine ⟨h, mul_left_cancel₀ hA ?_⟩
  calc
    _ = (A*f)*k'*(1-k) := by ring
    _ = k*k'*(g*(1-k)) := by rw [← hk]; ring
    _ = (A*f')*k*(1-k') := by rw [h, ← hk']; ring
    _ = _ := by ring

end CenteredJets

#print axioms CenteredJets.derivative_rank
#print axioms CenteredJets.first_center
#print axioms CenteredJets.second_center
#print axioms CenteredJets.minor_test
#print axioms CenteredJets.equal_columns
#print axioms CenteredJets.slope
#print axioms CenteredJets.weighted_box
#print axioms CenteredJets.rank_margin
#print axioms CenteredJets.height_separation
#print axioms CenteredJets.recover_ratios
