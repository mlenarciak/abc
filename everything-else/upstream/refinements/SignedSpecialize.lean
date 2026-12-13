module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import SignedLine
public import SignedCount
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import all OAI.NumberTheory.ABC.Effective.Line.Specialization
import all OAI.NumberTheory.ABC.Effective.Line.DegreeRestoration
import OAI.NumberTheory.ABC.Effective.Line.FrobeniusComparison
import OAI.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
import OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
import OAI.NumberTheory.ABC.Effective.Line.SpanIdentity


/-!
Allow a real signed loss in the space of forms.  The identity of
the positive-degree span uses at least the specified number of
factors.  Even for negative losses, the remaining factors do not
reduce the vanishing order, by Loss.mul_left.  This makes the
signed parameter valid through division and descent.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Signed

open ABC.Witt ABC.Vanishing ABC.Count ABC.Count.Sharp MvPolynomial Filter Specialize

variable {K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ℝ} {T : ℕ}

local notation "P" => (p ^ (s - 1) : ℕ)

local notation "Base" => Span.base (Fin 2) s K
local notation "R" => WP (Fin 2) s K
local notation "Y" => (X (1, 0) : R)

variable (c ε) in
/-- Space at weight B, with directional vanishing at nominal scale D less loss L. -/
def forms (B D : ℕ) (L : ℝ) : Submodule K R where
  carrier := {f | Homog (wt p) B f ∧ Loss p ε D L c f}
  zero_mem' := ⟨Homog.zero, Loss.zero⟩
  add_mem' h g := ⟨h.1.add g.1, Loss.add h.2 g.2⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [← C_mul']; exact Loss.mul_left h.2 _⟩

variable {B D : ℕ} {L : ℝ} {f : WP (Fin 2) s K}

lemma product {l : List R} {n : ℕ} (hn : n ≤ l.length)
    (h : ∀ g ∈ l, g ∈ forms c ε B D L) :
    l.prod ∈ forms c ε (l.length * B) (n * D) (n * L) := by
  constructor
  · clear hn n
    induction l with
    | nil =>
      rw [List.prod_nil, List.length_nil, zero_mul, Nat.cast_zero]
      exact Homog.one rfl
    | cons g l ih =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, List.length_cons, add_comm _ 1, add_mul, one_mul, Nat.cast_add]
      exact h.1.1.mul (ih h.2)
  · rw [Nat.cast_mul]
    exact Loss.list_prod_of_le (fun g hg => (h g hg).2) hn

/-- Pad to a common weight. -/
lemma pad {d : ℕ} (h : f ∈ forms c ε d D L) (hd : d ≤ B) :
    Y ^ B * f ∈ Submodule.span Base (forms c ε B D L : Set R) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr]
  have hm : Y ^ r * f ∈ forms c ε (d + r) D L := by
    refine ⟨?_, Loss.mul_left h.2 _⟩
    rw [Nat.cast_add, add_comm]
    exact (Y_deg r).mul h.1
  rw [pow_add, mul_assoc]
  exact Submodule.smul_mem _
    (⟨Y ^ d, pow_mem Y_base d⟩ : Base) (Submodule.subset_span hm)

/-- Put the generators into an auxiliary space of degree (T+1)P,
keeping the vanishing relative to degree (T+2)P. -/
lemma generator [CharP K p]
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) ((T+2) * P) L)
    (m : Fin 2 × Fin s →₀ ℕ) (hm : Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1))
    (j : Fin 2 × Fin s) :
    ∃ n : ℕ, Y ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈
      forms c ε ((T+1) * P) ((T+2) * P) (L+P) := by
  refine ⟨Finsupp.weight (slot p) m, ?_, ?_⟩
  · have hpow : Homog (wt p) P ((X j : R) ^ (p ^ (s-1-j.2.val))) := by
      have hx : Homog (wt p) ((p : ℝ) ^ j.2.val) (X j : R) := Homog.X rfl
      have hh := hx.pow (p ^ (s-1-j.2.val))
      rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel (by omega)] at hh
      simpa only [Nat.cast_pow] using hh
    convert ((Y_deg _).mul hpow).mul (hf.1.invDeriv m) using 1
    rw [← ABC.Witt.weight_natCast, slot_cast]
    push_cast
    ring
  · exact Loss.mul_left ((hf.2.invDeriv hc m).mono (by push_cast; linarith only [hm])) _

/-- Pad an identity to degree `p^n*(T+2)P` after clearing denominators. -/
lemma exists_base [CharP K p] [PerfectRing K p]
    (hs : Span.Identity (Fin 2) s T p)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) ((T+2) * P) L) (hne : f ≠ 0) :
    ∃ (n : ℕ) (g : R), let b := p^n * ((T+2) * P)
      g ≠ 0 ∧ g ∈ Base ∧
      g ∈ Submodule.span Base (forms c ε b b ((p:ℝ)^n * (L+P)) : Set R) := by
  obtain ⟨n, g, hg, hgbase, hgspan⟩ :=
    hs 1 _ hne (by simpa only [Nat.cast_mul, Nat.cast_pow] using hf.1.deg)
      (generator hc hf) (T+1)
  let b := p^n * ((T+2) * P)
  refine ⟨n, Y^b * g, mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hg,
    mul_mem (pow_mem Y_base _) hgbase, ?_⟩
  refine Submodule.span_induction (p := fun h _ =>
    Y^b * h ∈ Submodule.span Base (forms c ε b b ((p:ℝ)^n * (L+P)) : Set R))
    ?_ ?_ ?_ ?_ hgspan
  · rintro _ ⟨l, hl, hlo, hhi, rfl⟩
    rw [← Nat.cast_pow]
    exact pad (product hlo hl) (by
      unfold b
      rw [← mul_assoc, mul_comm _ (T+1), ← mul_assoc, mul_comm _ (T+2)]
      exact Nat.mul_le_mul_right _ hhi)
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    rw [mul_add (Y^b)]
    exact Submodule.add_mem _ hx hy
  · intro a _ _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

lemma nonvanishing_of_base
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0)
    (hne : f ≠ 0) (hf : f ∈ Base)
    (hspan : f ∈ Submodule.span Base (forms c ε B D L : Set R)) :
    ∃ g ∈ forms c ε B D L, waeval z g ≠ 0 := by
  refine Division.specialization (i := fun i => (i, 0)) (B := B)
    (by simp) (slot p) (by simp [slot]) _ hz ?_ ?_ hne hf hspan
  · rw [slot_cast]
    exact fun _ h => h.1
  · exact fun _ h => ⟨homo_step h.1, loss_step ha h.2⟩


lemma initial {d : ℝ} (hd : 0 ≤ d) (hs : 10000 ≤ s) (hε : 0 < ε)
    (h : ∀ i, Meets p ε d (pull (c i) f)) :
    Loss p (501/125*ε) d (-(1459/500 * ε / s * d)) c f := by
  have hs' : (10000:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have ha : 1459/500 * ε / s ≤ 1/1000 * ε := by
    rw [div_le_iff₀ hs0]
    linarith only [mul_le_mul_of_nonneg_left hs' hε.le, hε]
  intro i
  constructor
  · apply (h i).1.mono
    unfold goalWt
    linarith only [mul_le_mul_of_nonneg_right ha hd]
  · intro e he _
    apply ((h i).2 e he).mono
    unfold goalBase
    apply le_of_eq
    field_simp
    ring

lemma conclude [CharP K p] [PerfectRing K p]
    (span : Span.Identity (Fin 2) s T p)
    (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (hlog : 1/2 ≤ ε * (Real.log s + 321/125)) (hs : 10000 ≤ s) (hT : s^3 ≤ T)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0) :
    ∃ g, Deg (wt p) (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) g ∧
      Loss p (501/125*ε) (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) ((6 - 1459/500 * ε / s * ((↑(T+2 : ℕ) : ℝ) - 2)) * (p : ℝ) ^ (s-1)) c g ∧
      waeval z g ≠ 0 := by
  have hcast : ((T * P : ℕ) : ℝ) = T * (p : ℝ) ^ (s-1) := by simp
  obtain ⟨q, hq, hhomog, hstrong⟩ :=
    ABC.Count.Sharp.count hcast hlog (by omega) hT hε hε' c
  let a := -(1459/500 * ε / s * (T * P : ℕ))
  have hforms : q ∈ forms c (501/125*ε) (T * P) ((T+2)*P) (a + P) := by
    refine ⟨hhomog, ?_⟩
    have loss := initial (by positivity) hs hε hstrong
    rw [add_mul, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
    exact loss.raise (by positivity) (Nat.cast_nonneg P)
  obtain ⟨n, h, hne, hb, hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hd : Deg (wt p) ((p : ℝ)^n * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))) g := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  have hf : Loss p (501/125*ε) ((p : ℝ)^n * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)))
      ((p : ℝ)^n * ((a+P)+P)) c g := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hl
  obtain ⟨u, hu, hlu, hne'⟩ := descend hc n hd
    (hf.mono (le_add_of_nonneg_right (by positivity))) heval
  refine ⟨u, hu, ?_, hne'⟩
  apply hlu.mono
  apply le_of_eq
  unfold a
  push_cast
  ring

end OAI.NumberTheory.ABC.Effective.Line.Signed

namespace ABCHeight.Sharp

open OAI.NumberTheory.ABC.Effective.Line Filter

public theorem signedLine : SignedLine := by
  intro ε s T _ hε hε' hlog hs hT
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  have span : ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p :=
    (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
      (fun _ h => Span.identity h)
  filter_upwards [span] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact Signed.conclude hp hε hε' hlog hs (by omega) hc ![x,y] hy ha

end ABCHeight.Sharp
