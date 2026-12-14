import WittEndFace

/-!
# Endpoint inequality for the leading ordinary Witt-coordinate support

One parameter isolates the weighted index and a second parameter
separates the tail. The surviving polynomial has prescribed factors
at zero and at minus one.
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial Filter

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {n m : ℕ}

/-- An explicit finite threshold on N suffices once the leading pair
has been chosen. -/
theorem endpoint_at {N i : ℕ} {d : Exp}
    (hn : ∀ i ∈ I, i ≤ n) (hm : Opposite p I f m)
    (hN : endSize p I f N) (hl : Leading p N I f i d) :
    Index p i d + i ≤ n + m + p * tailWt p d := by
  have hd := (natDegree_le_of_dvd (hl.endPoly_dvd hn) hl.endPoly_ne).trans
    (hl.endPoly_upper hm hN)
  have hc : (1 + X : Polynomial k).natDegree = 1 := by
    simpa only [C_1,add_comm] using natDegree_X_add_C (1 : k)
  have hne : (1 + X : Polynomial k) ≠ 0 := by intro hz; simp [hz] at hc
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hne),
    natDegree_X_pow,natDegree_pow,hc,mul_one] at hd
  omega

/-- Uniform endpoint inequality for all sufficiently large separating
weights. Existence of a leading pair is independent of this step. -/
theorem endpoint (hn : ∀ i ∈ I, i ≤ n) (hm : Opposite p I f m) :
    ∀ᶠ N : ℕ in atTop, ∀ i d, Leading p N I f i d →
      Index p i d + i ≤ n + m + p * tailWt p d := by
  exact (endSize_eventually p I f).mono fun _ hN _ _ hl => endpoint_at hn hm hN hl

end ABCHeight.WittArc
