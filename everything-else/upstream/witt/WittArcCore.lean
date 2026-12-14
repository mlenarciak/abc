import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Weighted support for polynomials on Witt vectors

Coordinate `j` is the ordinary Witt coordinate, indexed from zero.
Multiplying the Witt vector by the Teichmüller lift of a scalar scales
coordinate `j` by the scalar raised to `p ^ j`.
-/

noncomputable section

namespace ABCHeight.WittArc

abbrev Exp := ℕ →₀ ℕ
abbrev MP (k : Type*) [CommSemiring k] := MvPolynomial ℕ k

def wt (p : ℕ) (d : Exp) : ℕ := d.sum fun j e => p ^ j * e

def tailWt (p : ℕ) (d : Exp) : ℕ := d.sum fun j e => if j = 0 then 0 else p ^ j * e

def Fits (h : ℕ) (d : Exp) : Prop := ∀ j ∈ d.support, j < h

def Index (p i : ℕ) (d : Exp) : ℕ := i + p * wt p d

def Active {k : Type*} [Field k] (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) : Prop :=
  i ∈ I ∧ d ∈ (f i).support

def Leading {k : Type*} [Field k] (p N : ℕ) (I : Finset ℕ) (f : ℕ → MP k)
    (i : ℕ) (d : Exp) : Prop :=
  Active I f i d ∧
  ∀ r e, Active I f r e → Index p r e ≤ Index p i d ∧
    (Index p r e = Index p i d → tailWt N e ≤ tailWt N d ∧
      (tailWt N e = tailWt N d → (∀ j, 0 < j → e j = d j) ∧ i ≤ r))

def Opposite {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] (I : Finset ℕ)
    (f : ℕ → MP k) (m : ℕ) : Prop :=
  ∀ W : WittVector p k, ∃ P : Polynomial k, P.natDegree ≤ m ∧
    ∀ x : k, P.eval x = ∑ i ∈ I, x ^ i *
      MvPolynomial.eval (W + WittVector.teichmuller p (x ^ p)).coeff (f i)

end ABCHeight.WittArc
