import Mathlib.NumberTheory.Multiplicity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

namespace PrimeExteriorUnits

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def base : ℤ := 29 ^ 512
def coeff : ℤ := 169 * 29 ^ 454
def row (j : ℕ) : ℤ := 1 + coeff * base ^ j

/-- Every row has a factor of five. -/
theorem row_five (j : ℕ) : (5 : ℤ) ∣ row j := by
  have ha : base ≡ 1 [ZMOD 5] := by decide
  have hc : coeff ≡ -1 [ZMOD 5] := by decide
  have he := (Int.ModEq.refl (n := 5) 1).add (hc.mul (ha.pow j))
  simpa [row, Int.modEq_zero_iff_dvd] using he

/-- Exact 5-adic separation before dividing rows by five. -/
theorem row_difference (j n : ℕ) :
    emultiplicity (5 : ℤ) (row (j+n) - row j) = 1 + emultiplicity (5 : ℕ) n := by
  have hp : Prime (5 : ℤ) := by norm_num
  have hc : ¬ (5 : ℤ) ∣ coeff := by decide
  have ha : ¬ (5 : ℤ) ∣ base := by decide
  have ha1 : (5 : ℤ) ∣ base - 1 := by decide
  have hv : emultiplicity (5 : ℤ) (base - 1) = 1 := by
    exact emultiplicity_eq_of_dvd_of_not_dvd (k := 1) (by decide) (by decide)
  have hu : emultiplicity (5 : ℤ) (coeff * base ^ j) = 0 := by
    apply emultiplicity_eq_zero.mpr
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hc h
    · exact ha (hp.dvd_of_dvd_pow h)
  have he := Int.emultiplicity_pow_sub_pow (p := 5) (by decide) (by decide)
    (x := base) (y := 1) ha1 ha n
  rw [show row (j+n) - row j = (coeff * base ^ j) * (base ^ n - 1) by
    simp only [row, pow_add]; ring, emultiplicity_mul hp, hu, zero_add]
  simpa [hv] using he

/-- Multiplication by a unit whose change is one digit deeper preserves
the first differing digit of the inputs. -/
theorem triangular_step {p r u v a₀ a₁ w₀ w₁ : ℤ} (hp : Prime p)
    (ha : a₁ - a₀ = r * u) (hw : w₁ - w₀ = r * p * v)
    (hu : ¬ p ∣ u) (hw₁ : ¬ p ∣ w₁) :
    ∃ z, a₁*w₁-a₀*w₀ = r*z ∧ ¬ p ∣ z := by
  refine ⟨u*w₁+a₀*p*v, ?_, ?_⟩
  · linear_combination w₁ * ha + a₀ * hw
  · have hd : p ∣ a₀*p*v := ⟨a₀*v, by ring⟩
    intro h
    have h' : p ∣ u*w₁ := by
      simpa using dvd_sub h hd
    exact (hp.dvd_mul.mp h').elim hu hw₁

/-- Modulo five nonsquares are exactly the residues two and three. -/
theorem residue_test (r : ZMod 5) :
    (¬ ∃ x : ZMod 5, x ^ 2 = r) ↔ r = 2 ∨ r = 3 := by
  constructor
  · intro hn
    fin_cases r
    · exact (hn ⟨0, by decide⟩).elim
    · exact (hn ⟨1, by decide⟩).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hn ⟨2, by decide⟩).elim
  · rintro (rfl | rfl) ⟨x, hx⟩ <;> fin_cases x <;> revert hx <;> decide

/-- No combination of at most `budget` columns gives the target, so
the columns span a space of dimension greater than `budget`. -/
theorem projected_rank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {columns : Set V} [Module.Finite K (Submodule.span K columns)]
    {target : V} {budget : ℕ} (ht : target ∈ Submodule.span K columns)
    (h : ∀ c : V →₀ K, (c.support : Set V) ⊆ columns → c.support.card ≤ budget →
      c.sum (fun v a ↦ a • v) ≠ target) :
    budget < Module.finrank K (Submodule.span K columns) := by
  by_contra! hdim
  obtain ⟨c, hc, hsub, heq⟩ :=
    Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp ht
  exact h c hsub (hc.trans hdim) heq

/-- The order forced by the local power-residue symbols prescribes the hit
index, including even moduli. -/
theorem prescribed_index {G : Type*} [Group G] (g : G) (a j m : ℕ)
    (horder : orderOf g = 256*m) (hhit : g^(256*j) = g^(256*a)) :
    j ≡ a [MOD m] := by
  have he := (pow_eq_pow_iff_modEq.mp hhit)
  rw [horder] at he
  exact Nat.ModEq.mul_left_cancel' (by decide : 256 ≠ 0) he

#print axioms row_five
#print axioms row_difference
#print axioms triangular_step
#print axioms residue_test
#print axioms projected_rank
#print axioms prescribed_index

end PrimeExteriorUnits
