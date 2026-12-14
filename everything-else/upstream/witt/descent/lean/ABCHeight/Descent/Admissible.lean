import ABCHeight.Descent.Transport

/-!
# Polynomial inputs and the terminal cases

Slot i : ℕ denotes the variable Y_(i+2). Thus Y_1 is absent by
construction. The two signed energy bounds give exact homogeneity.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F : Type*} [Field F]

def Ceiling (w : ℕ → ℕ) (L : ℝ) (P : ZP ℕ F) : Prop :=
  Cap (charge 1 (fun i => (w i:ℝ))) L P

structure Admissible (s : Finset F) (D : F → ℝ) (r : ℕ) (L : ℝ) (P : ZP ℕ F) : Prop where
  nonzero : P ≠ 0
  energy : Energy (2+·) L P
  ceiling : Ceiling (2+·) L P
  strong : Strong (mass P) P
  range : InRange (2+·) ((r:ℝ)+2) P
  tags : ∀ c ∈ s, Tag (mass P) (D c) (translate (2+·) c P)

variable {s : Finset F} {D : F → ℝ} {r : ℕ} {L : ℝ} {P : ZP ℕ F}

lemma closed_support {w : ℕ → ℕ} (hr : InRange w ((r:ℝ)+2) P)
    (ht : ∀ i, r < w i) {d : Option ℕ →₀ ℕ} (hd : d ∈ P.support) :
    d.some = 0 := by
  ext i
  by_contra he
  have hh : some i ∈ d.support := Finsupp.mem_support_iff.mpr he
  have hl : (w i:ℝ)+2 ≤ (r:ℝ)+2 := hr d hd _ hh
  have hg : (r:ℝ) < w i := by exact_mod_cast ht i
  linarith

lemma closed_mass {w : ℕ → ℕ} (hn : P ≠ 0)
    (hr : InRange w ((r:ℝ)+2) P) (ht : ∀ i, r < w i) : mass P = 0 := by
  obtain ⟨d,hd,hq⟩ := mass_witness (pack_ne hn)
  have hc := leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
  rw [← coeff_natDegree,pack_coeff,← MvPolynomial.mem_support_iff] at hc
  have hh := closed_support hr ht hc
  rw [Finsupp.some_optionElim] at hh
  rw [mass,← hq,hh,map_zero]

lemma closed_cost {w : ℕ → ℕ} (hn : P ≠ 0)
    (he : Energy w L P) (hr : InRange w ((r:ℝ)+2) P) (ht : ∀ i, r < w i)
    {d₀ : ℝ} (hc : Tag (mass P) d₀ (translate w 0 P)) : L ≤ d₀ ∧ 0 ≤ d₀ := by
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr hn
  have hz := closed_support hr ht hd
  have hl := he d hd
  rw [← Finsupp.optionElim_some d] at hl hd
  rw [weight_option,hz,map_zero] at hl
  rw [translate_zero] at hc
  have hh := hc _ _ hd
  rw [hz,map_zero,Nat.cast_zero] at hh
  constructor <;> linarith only [hl,hh,Nat.cast_nonneg (α:=ℝ) (mass P),
    Nat.cast_nonneg (α:=ℝ) (d none)]

theorem Admissible.small (h : Admissible s D r L P) (hz : 0 ∈ s) (hr : r ≤ 1) :
    L ≤ D 0 :=
  (closed_cost h.nonzero h.energy h.range (fun i => by omega) (h.tags _ hz)).1

theorem Admissible.small_mass (h : Admissible s D r L P) (hr : r ≤ 1) : mass P = 0 :=
  closed_mass h.nonzero h.range (fun i => by omega)

end ABCHeight.Descent.Tangent
