module

public import Mathlib
public import OAI.NumberTheory.ABC.Rational.Base
import all OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.Deduction

/-! A valuation-one correction for two perfect powers in a primitive triple.
The near-maximal radical of such a triple has to place almost all its mass
on the third term. -/
@[expose] public section
namespace ABCHeight.Powers
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational Real

noncomputable def simple (n : ℕ) := max 0 (2 * log (radical n) - log n)
noncomputable def mass (t : Triple) := ∑ i, simple (t.val i)

theorem power_rad {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (d:ℝ) * log (radical (n^d)) ≤ log (n^d : ℕ) := by
  have hrad (x : ℕ) : radical x = UniqueFactorizationMonoid.radical x := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  rw [hrad, UniqueFactorizationMonoid.radical_pow _ hd.ne', Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log
    (Nat.cast_pos.mpr (Nat.radical_pos _))
    (Nat.cast_le.mpr (Nat.radical_le_self_iff.mpr hn.ne'))) (by positivity)

theorem mass_of_powers (t : Triple) {d r s : ℕ} (hd : 0 < d)
    (hc : t.c = r^d) (ha : t.a = s^d ∨ t.b = s^d) :
    2*t.R - (1 + 4/(d:ℝ))*t.H ≤ mass t := by
  have hd' : 0 < (d:ℝ) := by positivity
  have rad {n m : ℕ} (hm : 0 < m) (h : m = n^d) (hH : log m ≤ t.H) :
      log (radical m) ≤ t.H/d := by
    have hn : 0 < n := by by_contra! h0; rw [h, Nat.eq_zero_of_le_zero h0, zero_pow hd.ne'] at hm; omega
    rw [le_div_iff₀' hd', h]
    rw [h] at hH
    exact (power_rad hn hd).trans hH
  have hrc := rad t.cpos hc le_rfl
  have hr := sum_log_rad t
  rw [Fin.sum_univ_three] at hr
  change log (radical t.a) + log (radical t.b) + log (radical t.c) = t.R at hr
  have hl (i : Fin 3) : 2*log (radical (t.val i)) - t.H ≤ mass t :=
    le_trans (le_trans (sub_le_sub_left (Probes.entry_le t i) _) (le_max_right 0 _))
      (Finset.single_le_sum (f := fun j => simple (t.val j)) (fun _ _ => le_max_left _ _)
        (Finset.mem_univ i))
  have hmul : 4/(d:ℝ)*t.H = 4*(t.H/d) := by ring
  rcases ha with ha|hb
  · have hra := rad t.apos ha (Probes.entry_le t 0)
    have hlb : 2*log (radical t.b) - t.H ≤ mass t := hl 1
    linarith only [hra,hrc,hr,hlb,hmul]
  · have hrb := rad t.bpos hb (Probes.entry_le t 1)
    have hla : 2*log (radical t.a) - t.H ≤ mass t := hl 0
    linarith only [hrb,hrc,hr,hla,hmul]

/-- A common conclusion of the revised counting estimates at fixed height. -/
def Grant (H ε τ : ℝ) : Prop :=
  ∀ t : Triple, H ≤ t.H →
    (1 - (1591/500*ε + τ)) * t.H - 11/125*ε * log t.a + 109/100*ε * mass t < t.R

theorem two_powers {H ε τ : ℝ} (g : Grant H ε τ)
    (he : 0 < ε) (hu : ε ≤ 1/8) {t : Triple} (hh : H ≤ t.H)
    {d r s : ℕ} (hd : 0 < d) (hc : t.c = r^d) (ha : t.a = s^d ∨ t.b = s^d)
    {η : ℝ} (budget : (109/50 + 109/25/(d:ℝ) + 109/50*η)*ε + τ ≤ η) :
    (1-η)*t.H < t.R := by
  have hm := mass_of_powers t hd hc ha
  have ht := t.H_pos
  have hl : log t.a ≤ t.H := Probes.entry_le t 0
  have hp : 0 < 1 - 109/50 * ε := by linarith
  apply lt_of_mul_lt_mul_left _ hp.le
  linear_combination g t hh + (109/100 * ε) * hm + (11/125*ε) * hl + t.H * budget

theorem ordered_powers {H ε τ : ℝ} (g : Grant H ε τ)
    (he : 0 < ε) (hu : ε ≤ 1/8) {d r s : ℕ} (hd : 0 < d) (hs : 0 < s) (hr : s < r)
    (cop : r.Coprime s) (hh : H ≤ log (r^d : ℕ))
    {η : ℝ} (budget : (109/50 + 109/25/(d:ℝ) + 109/50*η)*ε + τ ≤ η) :
    (1-η)*log (r^d : ℕ) < log (radical (s^d * (r^d - s^d) * r^d)) := by
  have hp := Nat.pow_lt_pow_left hr hd.ne'
  have ha : s^d + (r^d-s^d) = r^d := by omega
  have hc : Nat.Coprime (s^d) (r^d-s^d) := by
    apply Nat.coprime_self_add_right.mp
    rw [ha]
    exact (cop.symm.pow_left d).pow_right d
  rcases le_total (s^d) (r^d - s^d) with h|h
  · let t : Triple := ⟨s^d, r^d - s^d, r^d, pow_pos hs d, h, ha, hc⟩
    exact two_powers g he hu (t := t) hh hd (r := r) (s := s) rfl (.inl rfl) budget
  · let t : Triple := ⟨r^d - s^d, s^d, r^d, by omega, h, by omega, hc.symm⟩
    rw [Nat.mul_comm (s^d) (r^d-s^d)]
    exact two_powers g he hu (t := t) hh hd (r := r) (s := s) rfl (.inr rfl) budget

#print axioms ordered_powers

#print axioms mass_of_powers
#print axioms two_powers
end ABCHeight.Powers
