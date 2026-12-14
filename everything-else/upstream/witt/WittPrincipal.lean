import WittSharp

/-!
# Opposite degree bounds for principal Witt units

A polynomial in the coordinates of a principal unit omits the initial one.
Variable `j` is the coordinate in Witt position `j+1` and has weight `p^(j+1)`.
-/

noncomputable section

open WittVector

namespace ABCHeight.WittArc

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]

def principalWeight (p : ℕ) (d : Exp) : ℕ := d.sum fun j e => p^(j+1) * e

theorem principalWeight_eq (p : ℕ) (d : Exp) :
    principalWeight p d = p * wt p d := by
  rw [principalWeight, wt, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ', mul_assoc]

theorem principal_mul (Z T : WittVector p k) :
    (1 + verschiebung Z) * (1 + verschiebung T) =
      1 + verschiebung (Z + T + (p : WittVector p k) * Z * T) := by
  have hp : (p : WittVector p k) * Z * T = Z * frobenius (verschiebung T) := by
    rw [frobenius_verschiebung]; ring
  rw [hp, map_add, map_add, verschiebung_mul_frobenius]
  ring

theorem principal_succ (Z : WittVector p k) (j : ℕ) :
    (1 + verschiebung Z : WittVector p k).coeff (j+1) = Z.coeff j := by
  simpa only [map_one] using teich_add_V (1 : k) Z j

/-- Two polynomial descriptions, one on principal units and the other on
their inverses. The identity only has to hold on the given field. -/
def Presents (p : ℕ) [Fact p.Prime] (Q R : MP k) : Prop :=
  ∀ U V : WittVector p k, U.coeff 0 = 1 → V.coeff 0 = 1 → U * V = 1 →
    MvPolynomial.eval (fun j => U.coeff (j+1)) Q =
      MvPolynomial.eval (fun j => V.coeff (j+1)) R

theorem Presents.onInverse {Q R : MP k} (he : Presents p Q R) : OnInverse p Q R := by
  intro Z T h
  have hz : ∀ W : WittVector p k, (1 + verschiebung W : WittVector p k).coeff 0 = 1 :=
    fun W => by rw [add_coeff_zero, one_coeff_zero, verschiebung_coeff_zero, add_zero]
  have h' := he _ _ (hz Z) (hz T) (by rw [principal_mul, h, map_zero, add_zero])
  simp only [principal_succ] at h'
  exact h'

/-- For length `s = h+2` and top exponent `d h`, the total cost is at least
`s * p^(s-1) * d h`. The polynomial in inverse coordinates may use arbitrarily
many coordinates, as long as it respects its degree bound. -/
theorem two_weights [Infinite k] [CharP k p] {h n m : ℕ} {Q R : MP k}
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, principalWeight p e ≤ n)
    (hm : ∀ e ∈ R.support, principalWeight p e ≤ m)
    (he : Presents p Q R) {d : Exp} (hd : d ∈ Q.support) :
    (h+2) * p^(h+1) * d h ≤ n + m := by
  have hp := (Fact.out : p.Prime).pos
  have toBase {a : ℕ} {P : MP k} (hw : ∀ e ∈ P.support, principalWeight p e ≤ a) :
      ∀ e ∈ P.support, wt p e ≤ a / p := by
    intro e hh
    rw [Nat.le_div_iff_mul_le hp, mul_comm, ← principalWeight_eq]
    exact hw e hh
  calc
    _ = p * ((h+2) * (p^h * d h)) := by rw [pow_succ]; ring
    _ ≤ p * (n/p + m/p) :=
      Nat.mul_le_mul_left p (sharp hQ (toBase hn) (toBase hm) he.onInverse hd)
    _ ≤ _ := by
      rw [mul_add]
      exact Nat.add_le_add (Nat.mul_div_le n p) (Nat.mul_div_le m p)

end ABCHeight.WittArc
