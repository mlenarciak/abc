import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
Selected finite steps from *Bounding the number of families on a power grid*.
The full interpolation and specialization theorems are in the paper.
-/

namespace GridFamilies

section Paths

variable {G : Type*} [Group G]

/-- Later permutations act on the left. -/
def pathProd (g : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => g n * pathProd g n

theorem telescope (σ : ℕ → G) (b : ℕ) :
    pathProd (fun j => (σ (j+1))⁻¹ * σ j) b = (σ b)⁻¹ * σ 0 := by
  induction b with
  | zero => simp [pathProd]
  | succ b ih =>
    rw [pathProd, ih, mul_assoc, ← mul_assoc (σ b), mul_inv_cancel, one_mul]

end Paths


section Labels

variable {ι : Type*}

/-- If both initial permutations fix the marked root and the final
permutations agree, every corresponding ordered product sends the
marked pair to the diagonal, including after a common left action. -/
theorem marked_pair (σ τ : ℕ → Equiv.Perm ι) (b : ℕ) (a : ι)
    (hs : σ 0 a = a) (ht : τ 0 a = a) (h : σ b = τ b) (π : Equiv.Perm ι) :
    (π * pathProd (fun j => (σ (j+1))⁻¹ * σ j) b) a =
      (π * pathProd (fun j => (τ (j+1))⁻¹ * τ j) b) a := by
  rw [telescope, telescope, h]
  simp only [Equiv.Perm.mul_apply, hs, ht]

variable [DecidableEq ι] {K : Type*} [Field K]

/-- Evaluation of the paired interpolation numerator at a marked root. -/
theorem root_interpolation (s : Finset ι) (x y : ι → K) (Δ : K)
    {a : ι} (ha : a ∈ s)
    (hx : ∀ i ∈ s, i ≠ a → x i ≠ x a) :
    Δ * (∑ i ∈ s, y i * ∏ j ∈ s.erase i, (x a - x j) / (x i - x j)) =
      Δ * y a := by
  rw [Finset.sum_eq_single a]
  · have hprod :
        (∏ j ∈ s.erase a, (x a - x j) / (x a - x j)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      apply div_self
      exact sub_ne_zero.mpr (Ne.symm (hx i hmem hne))
    rw [hprod, mul_one]
  · intro i _ hne
    have hh := Finset.mem_erase.mpr (show a ≠ i ∧ a ∈ s from ⟨Ne.symm hne, ha⟩)
    rw [Finset.prod_eq_zero hh (by simp), mul_zero]
  · exact fun h => (h ha).elim

end Labels


section Divisibility

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The order-parity step of the general cofactor application,
without introducing a valuation. -/
theorem odd_factor {F B Z Y : R} (hf : Prime F)
    (hb : ¬ F ∣ B) (h : B * F * Z = Y ^ 2) :
    F ∣ Z := by
  have hy : F ∣ Y ^ 2 := by
    rw [← h]
    exact ⟨B * Z, by ring⟩
  obtain ⟨W, hw⟩ := hf.dvd_of_dvd_pow hy
  have hz : B * Z = F * W ^ 2 := by
    apply mul_left_cancel₀ hf.ne_zero
    rw [hw] at h
    convert h using 1 <;> ring
  exact (hf.dvd_or_dvd (show F ∣ B * Z from ⟨W ^ 2, hz⟩)).resolve_left hb

/-- At each step of the cyclic expansion, divisibility of a small
coefficient by the modulus forces its vanishing. -/
theorem strip_zeros (F : R) (hf : F ≠ 0) (e : ℕ) (c : ℕ → R)
    (h : F ^ e ∣ ∑ i ∈ Finset.range e, c i * F ^ i)
    (hs : ∀ i < e, F ∣ c i → c i = 0) :
    ∀ i < e, c i = 0 := by
  induction e generalizing c with
  | zero => omega
  | succ e ih =>
    let T := ∑ i ∈ Finset.range e, c (i+1) * F ^ i
    have hsum : (∑ i ∈ Finset.range (e+1), c i * F ^ i) = F * T + c 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one]
      unfold T
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [hsum] at h
    obtain ⟨U, hu⟩ := h
    have hzero := hs 0 (by omega) (by
      refine ⟨F ^ e * U - T, ?_⟩
      rw [mul_sub, ← mul_assoc, ← pow_succ', ← hu]
      ring)
    rw [hzero, add_zero, pow_succ', mul_assoc] at hu
    have hd : F ^ e ∣ T := ⟨U, mul_left_cancel₀ hf hu⟩
    intro i hi
    cases i with
    | zero => exact hzero
    | succ i =>
      exact ih (fun i => c (i+1)) hd (fun j hj => hs (j+1) (by omega)) i (by omega)


/-- Cancel the prescribed power of a prime from the raw coefficient
while retaining a factor coprime to this prime. -/
theorem remove_formal {F A C : R} {e j : ℕ} (hf : Prime F)
    (ha : ¬ F ∣ A) (h : A ^ j ∣ F ^ e * C) :
    A ^ j ∣ C := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    apply ih
    obtain ⟨V, hv⟩ := h
    rw [pow_succ', mul_assoc] at hv
    have hh : F ∣ A ^ j * V := ⟨F ^ e * C, hv.symm⟩
    obtain ⟨W, hw⟩ := (hf.dvd_or_dvd hh).resolve_left (fun h => ha (hf.dvd_of_dvd_pow h))
    refine ⟨W, ?_⟩
    apply mul_left_cancel₀ hf.ne_zero
    rw [hv, hw]
    ring

variable {S : Type*} [CommRing S] [IsDomain S]

/-- One of the two residual extreme coefficients carries the full
power of the numerical divisor. Formal and numerical rings may differ. -/
theorem lower_or_upper (φ : R →+* S) {F A B C D : R} {p : S} {j e f : ℕ}
    (hf : Prime F) (hr : ¬ (F ∣ A ∧ F ∣ B))
    (hl : A ^ j ∣ F ^ e * C) (ht : B ^ j ∣ F ^ f * D)
    (he : φ A = p * φ B) (hd : p ^ 2 ∣ φ F) (hp : p ≠ 0) :
    p ^ j ∣ φ C ∨ p ^ j ∣ φ D := by
  by_cases ha : F ∣ A
  · right
    have hb : ¬ F ∣ B := fun h => hr ⟨ha, h⟩
    obtain ⟨V, hv⟩ := remove_formal hf hb ht
    obtain ⟨W, hw⟩ := ha
    obtain ⟨U, hu⟩ := hd
    have hpb : p ∣ φ B := by
      refine ⟨U * φ W, ?_⟩
      apply mul_left_cancel₀ hp
      rw [← he, hw, map_mul, hu]
      ring
    rw [hv, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpb j) _
  · left
    obtain ⟨V, hv⟩ := remove_formal hf ha hl
    have hpa : p ∣ φ A := ⟨_, he⟩
    rw [hv, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpa j) _

/-- If the complementary divisor is too large to divide the residual
leading coefficient, both formal orders vanish. The numerical divisor
power must then survive in the residual constant coefficient. -/
theorem lower_forced (φ : R →+* S) {F A B C D : R} {p K : S} {j e f : ℕ}
    (hf : Prime F) (hr : ¬ (F ∣ A ∧ F ∣ B))
    (hl : A ^ j ∣ F ^ e * C) (ht : B ^ j ∣ F ^ f * D)
    (he : φ A = p * φ B) (hd : φ F = p * K) (hp : p ≠ 0)
    (hj : 0 < j) (hK : ¬ K ^ j ∣ φ D) (hc : ¬ φ F ∣ φ C) :
    ¬ F ∣ A ∧ ¬ F ∣ B ∧ p ^ j ∣ φ C := by
  have ha : ¬ F ∣ A := by
    intro h
    have hb : ¬ F ∣ B := fun h' => hr ⟨h, h'⟩
    obtain ⟨V, hv⟩ := remove_formal hf hb ht
    obtain ⟨W, hw⟩ := h
    have hk : K ∣ φ B := by
      refine ⟨φ W, ?_⟩
      apply mul_left_cancel₀ hp
      rw [← he, hw, map_mul, hd, mul_assoc]
    apply hK
    rw [hv, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hk j) _
  obtain ⟨V, hv⟩ := remove_formal hf ha hl
  have hpa : p ∣ φ A := ⟨_, he⟩
  have hb : ¬ F ∣ B := by
    rintro ⟨W, hw⟩
    have hfa : φ F ∣ φ A := by
      rw [he, hw, map_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    apply hc
    rw [hv, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (hfa.trans (dvd_pow_self _ hj.ne')) _
  refine ⟨ha, hb, ?_⟩
  rw [hv, map_mul, map_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpa j) _

end Divisibility

end GridFamilies

#print axioms GridFamilies.telescope
#print axioms GridFamilies.marked_pair
#print axioms GridFamilies.root_interpolation
#print axioms GridFamilies.odd_factor
#print axioms GridFamilies.strip_zeros
#print axioms GridFamilies.lower_or_upper
#print axioms GridFamilies.lower_forced
