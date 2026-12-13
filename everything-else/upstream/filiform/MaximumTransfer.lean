module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import ShiftSigned
public import DigitParameters
import all ShiftSpecialize
public import DigitTransport.OneTarget
import OAI.NumberTheory.ABC.Rational.Deduction
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import all OAI.NumberTheory.ABC.Effective.Line.Specialization
import all OAI.NumberTheory.ABC.Effective.Line.DegreeRestoration
import OAI.NumberTheory.ABC.Effective.Line.FrobeniusComparison
import OAI.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
import OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
import OAI.NumberTheory.ABC.Effective.Line.SpanIdentity
import OAI.RingTheory.LogValuation.Trivial

/-! The transfer is uniform in the nominal fraction of the full weight.
Only an initial nonzero homogeneous polynomial is required from the count. -/

noncomputable section

namespace ABCHeight.Shift

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open ABC.Witt ABC.Vanishing ABC.Count ABC.Effective.Line Filter

@[expose] public def Supply (s : ℕ) (r : ℝ) : Prop :=
  ∀ (T : ℕ), s^3 ≤ T → ∀ {p : ℕ} [Fact p.Prime] [NeZero s]
    {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K)),
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) (T*(p:ℝ)^(s-1)) f ∧
      Loss p 0 (r*(T*(p:ℝ)^(s-1))) 0 c f

end ABCHeight.Shift

namespace OAI.NumberTheory.ABC.Effective.Line.Shift

open ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter Specialize
open ABCHeight.Shift (Supply)

variable {K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ℝ} {T : ℕ}

local notation "P" => (p ^ (s - 1) : ℕ)

lemma from_supply [CharP K p] [PerfectRing K p]
    (span : Span.Identity (Fin 2) s T p)
    {r : ℝ} (hn : Supply s r) (hr : 0 ≤ r) (hr' : r ≤ 1) (hT : s^3 ≤ T)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0) :
    ∃ g, Deg (wt p) (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) g ∧
      Loss p 0 (r * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))) (6 * (p : ℝ) ^ (s-1)) c g ∧
      waeval z g ≠ 0 := by
  have hcast : ((T * P : ℕ) : ℝ) = T * (p : ℝ) ^ (s-1) := by simp
  obtain ⟨q,hq,hhomog,loss⟩ := hn T hT c
  have hforms : q ∈ forms c r (T * P) ((T+2)*P) P := by
    refine ⟨by rw [hcast];exact hhomog, ?_⟩
    have h := (loss.raise le_rfl (mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) P))).mono (L':=(P:ℝ))
      (by linarith only [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α:=ℝ) P)])
    convert h using 1
    push_cast
    ring
  obtain ⟨n, h, hne, hb, hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hd : Deg (wt p) ((p : ℝ)^n * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))) g := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  have hf : Loss p 0 ((p : ℝ)^n * (r * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))))
      ((p : ℝ)^n * ((P:ℝ)+P)) c g := by
    rw [mul_left_comm ((p:ℝ)^n)]
    simpa only [Nat.cast_mul, Nat.cast_pow] using hl
  obtain ⟨u, hu, hlu, hne'⟩ := scaledDescent hc n hd
    (hf.mono (le_add_of_nonneg_right (by positivity))) heval
  refine ⟨u, hu, ?_, hne'⟩
  apply hlu.mono
  apply le_of_eq
  push_cast
  ring

end OAI.NumberTheory.ABC.Effective.Line.Shift

namespace ABCHeight.Shift

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective.Line
open ABC.DigitTransport Real ABC.Rational Filter

public theorem witness_of_supply {s T : ℕ} [NeZero s] {r : ℝ} (hn : Supply s r)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hT : s^3+2 ≤ T) : Witness s T r 6 := by
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  have span : ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p :=
    (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
      (fun _ h => Span.identity h)
  filter_upwards [span] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact Shift.from_supply hp hn hr hr' (by omega) hc ![x,y] hy ha

public theorem from_bezout_exact (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ)) (hw : 100 ≤ w) (hws : w ≤ (s:ℝ))
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/8) (hn : Supply s (1-4/3*u))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.bezoutCost s w ≤ log c) :
    (1-4/3*u)*(log c-log (radical (a*b*c))) < (8/3*u+2/s+56/min (115*w) s)*log c := by
  obtain ⟨t, rfl, ab⟩ := Rational.reorder ha hb hadd cop
  rw [← ab]
  change (1-4/3*u)*(t.H-t.R) < (8/3*u+2/s+56/min (115*w) s)*t.H
  obtain ⟨P,hP,hPs,hPw⟩ := Digits.realize_bezout hw hws hs hH
  subst s
  let C : Setup := ⟨P,t,u,hu,hu',hP⟩
  by_contra! h
  have bad : C.wideDeficit := by
    change (8/3*u + 2/P.s + 56 * (1 / min (115*P.W) P.s)) * t.H ≤ (1-4/3*u)*(t.H-t.R)
    rw [hPw]
    simpa only [div_eq_mul_inv,one_mul] using h
  have hm : 10000 ≤ C.s := by exact_mod_cast ((by norm_num : (10000:ℝ) ≤ 10^10).trans hs)
  have ht : C.s ^ 3 + 2 ≤ C.T :=
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)) _).trans
      C.length_bound_le_degree
  have hn' : Witness C.s C.T C.rate 6 :=
    witness_of_supply (r:=1-4/3*u) hn (by linarith) (by linarith) ht
  obtain ⟨e⟩ := C.wideBuild hn' bad
  exact one_target shared _ _ e

public theorem from_bezout (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ)) (hw : 100 ≤ w) (hws : w ≤ (s:ℝ))
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/8) (hn : Supply s (1-4/3*u))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.bezoutCost s w ≤ log c) :
    (1-4/3*u)*(log c-log (radical (a*b*c))) < (8/3*u+58/min (115*w) s)*log c := by
  have h := from_bezout_exact shared hs hw hws hu hu' hn ha hb hadd cop hH
  have hw' : 0 < min (115*w) (s:ℝ) :=
    lt_min (by linarith only [hw]) (by linarith only [hs])
  refine h.trans_le (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _))
  have hc := one_div_le_one_div_of_le hw' (min_le_right ..)
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc]

#print axioms from_bezout_exact
#print axioms from_bezout
end ABCHeight.Shift
