module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import AsymLine
public import OAI.NumberTheory.ABC.Effective.Line.GenericSpan
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import all OAI.NumberTheory.ABC.Effective.Line.Specialization
import all OAI.NumberTheory.ABC.Effective.Line.DegreeRestoration
import OAI.NumberTheory.ABC.Effective.Line.FrobeniusComparison
import OAI.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
import OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
import OAI.NumberTheory.ABC.Effective.Line.SpanIdentity
import OAI.RingTheory.LogValuation.Trivial


/-! Affine thresholds are encoded using independent signed parameters per direction.
The real scales in `Loss` need not coincide with the homogeneous degree. -/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Asym

open ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter Specialize

open ABC.Zero OAI.RingTheory

/-- Keep each direction's own signed coefficients throughout the same restoration. -/
def Holds {K ι : Type} [Field K] (p : ℕ) {s : ℕ} [Fact p.Prime] [NeZero s]
    (ε v L : ι → ℝ) (c : ι → Matrix (Fin 2) (Fin 2) (Witt.W p s K))
    (f : WP (Fin 2) s K) : Prop :=
  ∀ i, Loss p (ε i) (v i) (L i) (fun _ : Unit => c i) f

section
variable {K ι : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {d : ℝ} {ε v L : ι → ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (Witt.W p s K)}
variable {f : WP (Fin 2) s K}

variable (hc : ∀ i, ∃ a : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * a = 1)
include hc

variable [PerfectRing K p] {x : Fin 2 → Witt.W p s K}

private lemma scaledStep
    (hd : Deg (wt p) (p * d) f)
    (hf : Holds p ε (fun i => p * v i) (fun i => p * L i + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Holds p ε v (fun i => L i + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  obtain ⟨g, r, hv⟩ := Root.greedy p
    ((LogValuation.trivialValuation K ℤ).comap (waeval x).toRingHom) (t := 0) le_rfl (by simp)
    s le_rfl f (by intro i j hj; omega)
  refine ⟨g, (r.degree hd).of_frobenius, ?_, ?_⟩
  · intro i
    apply Loss.of_frobenius
    refine ((hf i).reach (fun _ => hc i) r).mono ?_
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
    (hf : Holds p ε (fun i => (p : ℝ) ^ n * v i)
      (fun i => (p : ℝ) ^ n * L i + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Holds p ε v (fun i => L i + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, one_mul] at hd hf
    exact ⟨f, hd, hf, hx⟩
  | succ n ih =>
    simp only [pow_succ', mul_assoc] at hd hf
    obtain ⟨_, hd', hf', hx'⟩ := scaledStep hc (v := fun i => (p : ℝ) ^ n * v i)
      (L := fun i => (p : ℝ) ^ n * L i) hd hf hx
    exact ih hd' hf' hx'

end

variable {K ι : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : ι → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ι → ℝ} {T : ℕ}

local notation "P" => (p ^ (s - 1) : ℕ)

local notation "Base" => Span.base (Fin 2) s K
local notation "R" => WP (Fin 2) s K
local notation "Y" => (X (1, 0) : R)

variable (c ε) in
/-- Space at weight B, with directional vanishing at nominal scale D less loss L. -/
def forms (B : ℕ) (D L : ι → ℝ) : Submodule K R where
  carrier := {f | Homog (wt p) B f ∧ Holds p ε D L c f}
  zero_mem' := ⟨Homog.zero, fun _ => Loss.zero⟩
  add_mem' h g := ⟨h.1.add g.1, fun i => Loss.add (h.2 i) (g.2 i)⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [← C_mul']; exact fun i => Loss.mul_left (h.2 i) _⟩

variable {B : ℕ} {D L : ι → ℝ} {f : WP (Fin 2) s K}

lemma product {l : List R} {n : ℕ} (hn : n ≤ l.length)
    (h : ∀ g ∈ l, g ∈ forms c ε B D L) :
    l.prod ∈ forms c ε (l.length * B) (fun i => n * D i) (fun i => n * L i) := by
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
  · intro i
    exact Loss.list_prod_of_le (fun g hg => (h g hg).2 i) hn

/-- Pad to a common weight. -/
lemma pad {d : ℕ} (h : f ∈ forms c ε d D L) (hd : d ≤ B) :
    Y ^ B * f ∈ Submodule.span Base (forms c ε B D L : Set R) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr]
  have hm : Y ^ r * f ∈ forms c ε (d + r) D L := by
    refine ⟨?_, fun i => Loss.mul_left (h.2 i) _⟩
    rw [Nat.cast_add, add_comm]
    exact (Y_deg r).mul h.1
  rw [pow_add, mul_assoc]
  exact Submodule.smul_mem _
    (⟨Y ^ d, pow_mem Y_base d⟩ : Base) (Submodule.subset_span hm)

/-- Put the generators into an auxiliary space of degree (T+1)P,
retaining each scale and increasing the losses by P. -/
lemma generator [CharP K p]
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) D L)
    (m : Fin 2 × Fin s →₀ ℕ) (hm : Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1))
    (j : Fin 2 × Fin s) :
    ∃ n : ℕ, Y ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈
      forms c ε ((T+1) * P) D (fun i => L i + P) := by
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
  · intro i
    exact Loss.mul_left (((hf.2 i).invDeriv (fun _ => hc i) m).mono
      (by push_cast; linarith only [hm])) _

/-- Pad an identity to degree `p^n*(T+2)P` after clearing denominators. -/
lemma exists_base [CharP K p] [PerfectRing K p]
    (hs : Span.Identity (Fin 2) s T p)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) D L) (hne : f ≠ 0) :
    ∃ (n : ℕ) (g : R), let b := p^n * ((T+2) * P)
      g ≠ 0 ∧ g ∈ Base ∧
      g ∈ Submodule.span Base (forms c ε b
        (fun i => (p : ℝ)^n * D i) (fun i => (p:ℝ)^n * (L i + P)) : Set R) := by
  obtain ⟨n, g, hg, hgbase, hgspan⟩ :=
    hs 1 _ hne (by simpa only [Nat.cast_mul, Nat.cast_pow] using hf.1.deg)
      (generator hc hf) (T+1)
  let b := p^n * ((T+2) * P)
  refine ⟨n, Y^b * g, mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hg,
    mul_mem (pow_mem Y_base _) hgbase, ?_⟩
  refine Submodule.span_induction (p := fun h _ =>
    Y^b * h ∈ Submodule.span Base (forms c ε b
        (fun i => (p : ℝ)^n * D i) (fun i => (p:ℝ)^n * (L i + P)) : Set R))
    ?_ ?_ ?_ ?_ hgspan
  · rintro _ ⟨l, hl, hlo, hhi, rfl⟩
    simp only [← Nat.cast_pow]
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
  · exact fun _ h => ⟨homo_step h.1, fun i => loss_step (fun _ => ha i) (h.2 i)⟩


/-- The two signed parameters encode an arbitrary weight A and an arbitrary
affine order B e − C with C positive. The constant term fixes the nominal degree. -/
private lemma encode {s A B C : ℝ} (hs : 4 < s) (hC : 0 < C) :
    ∃ ε L : ℝ, (1/2 - ε/4)*(2*C) - L = A ∧
      ∀ e : ℝ, ((e-1)/2 - ε*e)*(2*C) - e*s*L = B*e-C := by
  let L := (4*A-3*C-B)/(s-4)
  have hL : L*(s-4) = 4*A-3*C-B := div_mul_cancel₀ _ (by linarith only [hs])
  let ε := (C-B-s*L)/(2*C)
  have hε : ε*(2*C) = C-B-s*L := div_mul_cancel₀ _ (by positivity)
  exact ⟨ε, L, by linarith only [hL, hε], fun e => by linarith only [congrArg (· * e) hε]⟩

/-- Uniform loss for independent affine thresholds. The homogeneous input degree
is TP, the output degree at most (T+2)P. The cost in each direction is 5P
in weighted order and 5esP in base order. -/
public lemma restore_affine [CharP K p] [PerfectRing K p]
    (span : Span.Identity (Fin 2) s T p) (hs : 4 < (s : ℝ))
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0)
    (hne : f ≠ 0) (hdeg : Homog (wt p) ((T:ℝ)*(p:ℝ)^(s-1)) f)
    (A B C : ι → ℝ) (hC : ∀ i, 0 < C i)
    (horders : ∀ i, Low (xWt p) (A i) (pull (c i) f) ∧
      ∀ e : ℕ, 0 < e → e < p → Low xBase (B i*e-C i) (powX p e (pull (c i) f))) :
    ∃ g, Deg (wt p) (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) g ∧
      (∀ i, Low (xWt p) (A i - 5*(p:ℝ)^(s-1)) (pull (c i) g) ∧
        ∀ e : ℕ, 0 < e → e < p →
          Low xBase (B i*e-C i - 5*e*s*(p:ℝ)^(s-1)) (powX p e (pull (c i) g))) ∧
      waeval z g ≠ 0 := by
  choose ε L hwt hbase using fun i => encode (A := A i) (B := B i) hs (hC i)
  have hforms : f ∈ forms c ε (T * P) (fun i => 2*C i) L := by
    refine ⟨by simpa only [Nat.cast_mul, Nat.cast_pow] using hdeg, ?_⟩
    intro i _
    constructor
    · rw [hwt i]
      exact (horders i).1
    · intro e he hep
      rw [hbase i]
      exact (horders i).2 e he hep
  obtain ⟨n, h, hne', hb, hspan⟩ := exists_base span hc hforms hne
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne' hb hspan
  have hd : Deg (wt p) ((p : ℝ)^n * (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1))) g := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  obtain ⟨u, hu, hlu, hne''⟩ := scaledDescent hc n hd
    (ε := ε) (v := fun i => 2*C i) (L := fun i => L i + P)
    (fun i => (hl i).mono (le_add_of_nonneg_right (by positivity))) heval
  refine ⟨u, hu, ?_, hne''⟩
  intro i
  constructor
  · apply (hlu i ()).1.mono
    rw [← hwt i, Nat.cast_pow]
    exact le_of_eq (by ring)
  · intro e he hep
    apply ((hlu i ()).2 e he hep).mono
    rw [← hbase i, Nat.cast_pow]
    exact le_of_eq (by ring)

end OAI.NumberTheory.ABC.Effective.Line.Asym

namespace ABCHeight.Asym

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Vanishing ABC.Count Filter

private lemma margins {s T M : ℕ} {u : ℝ} (hu : u = 1/(M:ℝ)) (hM : 1000 ≤ M)
    (hs : s = M^2) (hT : s^3 ≤ T) :
    4 < (s:ℝ) ∧ 322*(s:ℝ) ≤ T ∧ 6*(s:ℝ) ≤ u*T := by
  have hm : 1000 ≤ (M:ℝ) := by exact_mod_cast hM
  have hs₁ : 1000 * (M:ℝ) ≤ s := by
    have hh : M^2 ≤ s := by
      exact hs.ge
    have hh' : (M:ℝ)^2 ≤ s := by exact_mod_cast hh
    nlinarith only [hh', mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg M)]
  have hs₂ : 1000 ≤ (s:ℝ) := by linarith only [hm, hs₁]
  have ht : (s:ℝ)^2 ≤ T := by
    have hs₀ : 0 < s := by rw [hs]; positivity
    have hh : s^2 ≤ T := (Nat.pow_le_pow_right hs₀ (by decide : 2 ≤ 3)).trans hT
    exact_mod_cast hh
  refine ⟨by linarith, by nlinarith, ?_⟩
  rw [hu, one_div, inv_mul_eq_div]
  apply (le_div_iff₀ (by linarith only [hm] : (0:ℝ) < M)).mpr
  nlinarith only [ht, mul_le_mul_of_nonneg_left hs₁ (Nat.cast_nonneg s),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) M)]

/-- Restore the three prescribed vanishing orders at a common nonzero target. -/
public theorem line_input (count : CountInput) : LineInput := by
  intro s T M _ u hu hM hs hT
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  have ht : s^3 ≤ T := by omega
  obtain ⟨hs₁, ht₁, ht₂⟩ := margins hu hM hs ht
  have hu₀ : 0 ≤ u := by rw [hu]; positivity
  have span : ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p :=
    (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
      (fun _ h => Span.identity h)
  filter_upwards [span] with p hp
  intro _ K _ _ _ c hc x y hy ha
  let Q : ℝ := (p:ℝ)^(s-1)
  have hp₀ : 0 < p := (Fact.out (p := p.Prime)).pos
  have hQ : 0 < Q := by unfold Q; positivity
  let D : ℝ := T * Q
  have hD : 0 < D := mul_pos (by linarith only [ht₁, hs₁]) hQ
  obtain ⟨f, hf, hdeg, horders⟩ := count (D := D) rfl hu hM hs ht c
  let A (i : Fin 3) := (if i = 2 then 1/4 else 1/2-u)*D
  let B (i : Fin 3) := (if i = 2 then 1/16 else 1/2-2*u)*D
  let C (i : Fin 3) := (if i = 2 then 1/16 else 1)*D
  have hC : ∀ i, 0 < C i := by
    intro i
    unfold C
    split <;> positivity
  have hstart : ∀ i, Low (xWt p) (A i) (pull (c i) f) ∧
      ∀ e : ℕ, 0 < e → e < p → Low xBase (B i*e-C i) (powX p e (pull (c i) f)) := by
    intro i
    refine ⟨(horders i).1, ?_⟩
    intro e he _
    apply ((horders i).2 e he).mono
    unfold B C
    split <;> exact le_of_eq (by ring)
  obtain ⟨g, hg, hgorder, heval⟩ := OAI.NumberTheory.ABC.Effective.Line.Asym.restore_affine
    hp hs₁ hc ![x,y] hy ha hf hdeg A B C hC hstart
  refine ⟨g, hg, ?_, heval⟩
  intro i
  constructor
  · apply (hgorder i).1.mono
    unfold A D
    change (if i = 2 then 1/5 else 1/2-2*u) * (↑(T+2 : ℕ)*Q) ≤
      (if i = 2 then 1/4 else 1/2-u)*(T*Q) - 5*Q
    push_cast
    split
    · linarith only [mul_le_mul_of_nonneg_right (show (108:ℝ) ≤ T by linarith) hQ.le]
    · linarith only [mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ u*T by linarith) hQ.le,
        mul_nonneg hu₀ hQ.le]
  · intro e he hep
    by_cases hi : i = 2
    · by_cases he₁ : e = 1
      · rw [ite_eq_left hi, he₁, Nat.cast_one, sub_self, zero_div, zero_mul]
        exact Low.any xBase_nonneg
      apply ((hgorder i).2 e he hep).mono
      unfold B C D
      simp only [ite_eq_left hi, Nat.cast_add, Nat.cast_ofNat]
      have he₂ : (2:ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e by omega)
      have ht₃ : ((e:ℝ)-1)*(T-2:ℝ) ≥ 160*(e:ℝ)*s := by
        have h₁ : 320*(s:ℝ) ≤ (T:ℝ)-2 := by linarith only [ht₁, hs₁]
        linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (e:ℝ)-1 by linarith only [he₂]),
          mul_le_mul_of_nonneg_right he₂ (Nat.cast_nonneg s)]
      change _ * (_ * Q) ≤ _ - 5*e*s*Q
      linarith only [mul_le_mul_of_nonneg_right ht₃ hQ.le]
    · apply ((hgorder i).2 e he hep).mono
      unfold B C D
      simp only [ite_eq_right hi, Nat.cast_add, Nat.cast_ofNat]
      change _ * (_ * Q) ≤ _ - 5*e*s*Q
      have ht₃ : 5*(s:ℝ)+1 ≤ u*T := by linarith only [ht₂, hs₁]
      have he₀ : 0 ≤ (e:ℝ)*Q := by positivity
      linarith only [mul_le_mul_of_nonneg_right ht₃ he₀, mul_nonneg hu₀ he₀, hQ]

end ABCHeight.Asym
