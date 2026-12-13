module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import ShiftLine
public import ShiftCount
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import all OAI.NumberTheory.ABC.Effective.Line.Specialization
import all OAI.NumberTheory.ABC.Effective.Line.DegreeRestoration
import OAI.NumberTheory.ABC.Effective.Line.FrobeniusComparison
import OAI.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
import OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
import OAI.NumberTheory.ABC.Effective.Line.SpanIdentity
import OAI.RingTheory.LogValuation.Trivial


/-! The nominal directional degree is a real multiple of the homogeneous degree.
Multiplication, specialization and descent preserve the same multiplier. -/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Shift

open ABC.Witt ABC.Vanishing ABC.Count ABC.Count.Shift MvPolynomial Filter Specialize

open ABC.Zero OAI.RingTheory

section
variable {K ι : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {ε d v L : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (Witt.W p s K)}
variable {f : WP (Fin 2) s K}

variable (hc : ∀ i, ∃ a : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * a = 1)
include hc

variable [PerfectRing K p] {x : Fin 2 → Witt.W p s K}

private lemma scaledStep
    (hd : Deg (wt p) (p * d) f)
    (hf : Loss p ε (p * v) (p * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε v (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  obtain ⟨g, r, hv⟩ := Root.greedy p
    ((LogValuation.trivialValuation K ℤ).comap (waeval x).toRingHom) (t := 0) le_rfl (by simp)
    s le_rfl f (by intro i j hj; omega)
  refine ⟨g, (r.degree hd).of_frobenius, ?_, ?_⟩
  · apply Loss.of_frobenius
    refine (hf.reach hc r).mono ?_
    rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hs : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos s)]
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]
  · simp only [LogValuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      smul_zero, add_zero] at hv
    intro h
    rw [map_pow, h, zero_pow (Fact.out (p := p.Prime)).ne_zero, LogValuation.map_zero,
      LogValuation.trivialValuation_apply_of_ne_zero hx] at hv
    exact (WithBot.bot_lt_coe (0 : ℤ)).not_ge hv

private lemma scaledDescent (n : ℕ)
    (hd : Deg (wt p) ((p : ℝ) ^ n * d) f)
    (hf : Loss p ε ((p : ℝ) ^ n * v) ((p : ℝ) ^ n * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε v (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hd hf
    rw [one_mul] at hf
    exact ⟨f, hd, hf, hx⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hd hf
    rw [mul_assoc _ _ L] at hf
    obtain ⟨_, hd', hf', hx'⟩ := scaledStep hc hd hf hx
    exact ih hd' hf' hx'

end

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
  carrier := {f | Homog (wt p) B f ∧ Loss p 0 (ε * D) L c f}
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
  · rw [Nat.cast_mul, mul_left_comm ε]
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


lemma initial {d : ℝ} (hd : 0 ≤ d) (hε : 0 < ε)
    (h : ∀ i, Meets p ε d (pull (c i) f)) :
    Loss p 0 ((1-8/3*ε)*d) 0 c f := by
  intro i
  constructor
  · apply (h i).1.mono
    unfold goalWt
    linarith only [mul_nonneg hε.le hd]
  · intro e he _
    apply ((h i).2 e he).mono
    unfold goalBase
    apply le_of_eq
    ring

lemma conclude [CharP K p] [PerfectRing K p]
    (span : Span.Identity (Fin 2) s T p)
    (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (hlog : 1/2 ≤ ε * (Real.log s + 3073/1000)) (hs : 10000 ≤ s) (hT : s^3 ≤ T)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0) :
    ∃ g, Deg (wt p) (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) g ∧
      Loss p 0 ((1-8/3*ε) * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))) (6 * (p : ℝ) ^ (s-1)) c g ∧
      waeval z g ≠ 0 := by
  have hcast : ((T * P : ℕ) : ℝ) = T * (p : ℝ) ^ (s-1) := by simp
  obtain ⟨q, hq, hhomog, hstrong⟩ :=
    ABC.Count.Shift.count hcast hlog (by omega) hT hε hε' c
  have hforms : q ∈ forms c (1-8/3*ε) (T * P) ((T+2)*P) P := by
    refine ⟨hhomog, ?_⟩
    have loss := initial (by positivity) hε hstrong
    have hm : 0 ≤ (1-8/3*ε) * (P:ℝ) :=
      mul_nonneg (by linarith only [hε']) (by positivity)
    have h := (loss.raise le_rfl hm).mono (L':=(P:ℝ))
      (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) P)])
    convert h using 1
    push_cast
    ring
  obtain ⟨n, h, hne, hb, hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hd : Deg (wt p) ((p : ℝ)^n * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))) g := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  have hf : Loss p 0 ((p : ℝ)^n * ((1-8/3*ε) * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))))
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

open OAI.NumberTheory.ABC.Effective.Line Filter

public theorem signedLine : SignedLine := by
  intro ε s T _ hε hε' hlog hs hT
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  have span : ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p :=
    (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
      (fun _ h => Span.identity h)
  filter_upwards [span] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact Shift.conclude hp hε hε' hlog hs (by omega) hc ![x,y] hy ha

end ABCHeight.Shift
