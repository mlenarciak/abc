module

/- Derived from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The shared-cap transfer is conditional on the triangular input of
   shared-cap.tex. This module does not postulate or prove that input. -/

public import OAI.NumberTheory.ABC.Polar.Statement
public import OAI.NumberTheory.ABC.Polar.DualTransfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar.Shared

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Fintype

/-- All the exponents in one channel share a single budget. -/
def SharedKill {I J : Type} {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) : Prop :=
  ∀ (i : I) {g : MvPolynomial (I × Fin s) (ZMod p)},
    (∀ d ∈ g.support, q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) →
    r.L g = 0

/-- The shared-cap retraction, restricted to the Witt system actually used. -/
def SharedInput : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ} [NeZero s], Moments A → 100 ≤ s → s^3 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A)
        (card I * q * p ^ (s - 1) / 10000) q, SharedKill r


/-- The shared-cap polarization needed by the decoder. -/
def SharedPolar : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ} [NeZero s], Moments A → 100 ≤ s → s^3 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        (1 * q * (p : ℝ) ^ (s - 1)))

variable {p s : ℕ} {I J : Type}
variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]
variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)
lemma shared_axis [DecidableEq I] (hr : SharedKill r) (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      (1 * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ 1 * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [hr i]
    · simp
    · simpa using h)


theorem polar_of_shared (h : SharedInput) : SharedPolar := by
  intro I J _ _ _ _ A s q _ hA hs hq
  classical
  filter_upwards [h hA hs hq, eventually_gt_atTop (card I * q)] with p hp hb
  intro hp'
  obtain ⟨r',hr⟩ := hp
  let D := card I * q * p ^ (s - 1) / 10000
  have hpow : 0 < p ^ (s - 1) := pow_pos hp'.out.pos _
  have hD : (D : ℝ) < (p : ℝ) ^ s := by
    have h : D < p ^ s :=
      calc D ≤ card I * q * p ^ (s - 1) := Nat.div_le_self _ _
           _ < p * p ^ (s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
           _ = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ s by omega)]
    exact_mod_cast h
  have hdeg (f : WP J s (ZMod p))
      (h : Deg (wt p) ((card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at this ⊢
    rw [Nat.cast_le, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
    exact_mod_cast this
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := shared_axis r' hD hr
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩


#print axioms polar_of_shared
end OAI.NumberTheory.ABC.Polar.Shared
