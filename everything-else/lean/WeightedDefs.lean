import TriangleKernel

namespace WeightedABC

open UniqueFactorizationMonoid

def Allowed (r s : ℕ) : Prop :=
  0 < s ∧ s < r ∧ r.Coprime s ∧ Odd r ∧ Odd s ∧ ¬ 3 ∣ r ∧ ¬ 3 ∣ s

noncomputable def J (r s : ℕ) : ℕ := radical (r*s*(r-s)*(r+s))
noncomputable def D (r s : ℕ) : ℕ := FreshFactor.sf (r^4+s^4)
noncomputable def W (r s : ℕ) : ℝ := (J r s : ℝ) * Real.sqrt (D r s : ℝ)

def Pointwise : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r s : ℕ, Allowed r s →
    (r : ℝ)^(4-ε) ≤ C * W r s

def FiniteExceptions : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {x : ℕ × ℕ | Allowed x.1 x.2 ∧ W x.1 x.2 < (x.1 : ℝ)^(4-ε)}.Finite

theorem weight_pos {r s : ℕ} (h : Allowed r s) : 0 < W r s := by
  have hs := h.1
  have hq : 0 < r^4 + s^4 := by positivity
  obtain ⟨z, hz, _⟩ := TriangleKernel.representation (r^4+s^4)
  have hd : D r s ≠ 0 := by
    intro he
    change FreshFactor.sf (r^4+s^4) = 0 at he
    rw [he, Nat.mul_zero] at hz
    omega
  have hj : 0 < J r s := Nat.radical_pos _
  unfold W
  exact mul_pos (by exact_mod_cast hj) (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd))

theorem kernel_le (r s : ℕ) (h : 0 < r^4+s^4) : D r s ≤ r^4+s^4 := by
  obtain ⟨z, hz, _⟩ := TriangleKernel.representation (r^4+s^4)
  apply Nat.le_of_dvd h
  exact ⟨z^2, by simpa [D, mul_comm] using hz.symm⟩

end WeightedABC
