import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Order

/-!
The algebraic descent in Note 148. If all locally translated coefficients
of a nonconstant polynomial satisfy the local bounds, an affine polynomial
has the same property. Formulated over a domain to include Laurent rings.
The Subspace Theorem and the deduction of the initial bounds are external.
-/

namespace ShiftedCoefficients

open MvPolynomial

noncomputable section

variable {ι V A : Type*} [CommRing A]

def translate (u : ι → A) : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
  aeval (fun i => X i + C (u i))

theorem translate_derivative (u : ι → A) (i : ι) (f : MvPolynomial ι A) :
    translate u (pderiv i f) = pderiv i (translate u f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, pderiv_mul]
    by_cases h : j = i
    · subst j
      simp [translate]
    · simp [translate, h]

def Bounded (ok : V → A → Prop) (u : V → ι → A) (f : MvPolynomial ι A) : Prop :=
  ∀ v m, ok v (coeff m (translate (u v) f))

variable {ok : V → A → Prop} {u : V → ι → A} {f : MvPolynomial ι A}

theorem Bounded.derivative (h : Bounded ok u f)
    (mul : ∀ v a, ok v a → ∀ n : ℕ, ok v (a * (n + 1))) (i : ι) :
    Bounded ok u (pderiv i f) := by
  intro v m
  rw [translate_derivative, coeff_pderiv]
  exact mul _ _ (h _ _) _

theorem degree_drop (i : ι) (hne : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (pderiv i f).support
    (support_nonempty.mpr hne) (fun s => s.sum fun _ e => e)
  rw [mem_support_iff, coeff_pderiv] at hm
  have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [totalDegree, he]
  apply Nat.lt_of_succ_le
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at ht
  exact ht

variable [IsDomain A] [CharZero A]

theorem constant_of_partials (h : ∀ i, pderiv i f = 0) :
    f = C (coeff 0 f) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  rw [coeff_C_of_ne_zero hm]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have he := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h, coeff_zero, tsub_add_cancel_of_le hle] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

variable [Fintype ι]

/-- Recover a nonzero linear part and its locally bounded constant terms. -/
theorem affine_witness {f : MvPolynomial ι A} (mul : ∀ v a, ok v a → ∀ n : ℕ, ok v (a * (n + 1)))
    (hf : Bounded ok u f) (hn : ∀ a, f ≠ C a) :
    ∃ (c : ι → A) (b : A), (∃ i, c i ≠ 0) ∧ (∀ v i, ok v (c i)) ∧
      ∀ v, ok v (b + ∑ i, c i * u v i) := by
  classical
  by_cases h : ∀ i, ∃ a, pderiv i f = C a
  · choose c hc using h
    let l : MvPolynomial ι A := ∑ i, C (c i) * X i
    have hl : ∀ i, pderiv i l = C (c i) := by
      intro i
      simp [l, Pi.single_apply]
    have hz : ∀ i, pderiv i (f - l) = 0 := by
      intro i
      rw [map_sub, hc, hl, sub_self]
    let b := coeff 0 (f - l)
    have he : f = C b + l := sub_eq_iff_eq_add.mp (constant_of_partials hz)
    refine ⟨c, b, ?_, ?_, ?_⟩
    · by_contra! hzero
      apply hn b
      simpa [l, hzero] using he
    · intro v i
      have hd := hf.derivative mul i v 0
      simpa [hc, translate] using hd
    · intro v
      have ht : ok v (constantCoeff (translate (u v) f)) := hf v 0
      rw [he] at ht
      simpa [translate, l] using ht
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact affine_witness (f := pderiv i f) mul (hf.derivative mul i) hi
termination_by f.totalDegree
decreasing_by exact degree_drop i (by simpa using hi 0)

end

end ShiftedCoefficients

#print axioms ShiftedCoefficients.translate_derivative
#print axioms ShiftedCoefficients.Bounded.derivative
#print axioms ShiftedCoefficients.degree_drop
#print axioms ShiftedCoefficients.constant_of_partials
#print axioms ShiftedCoefficients.affine_witness
