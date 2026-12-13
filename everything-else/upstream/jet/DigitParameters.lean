module

/- Parameter interface for the revised digit, probe and mask construction.
   The choice of q and T adapts OpenAI's ABC/Effective/Rational/ParameterChoice.lean
   at openai/math 0a7d702, distributed under Apache-2.0. -/

public import DigitTransport.Params
import DigitTransport.Bounds

@[expose] public section
noncomputable section

namespace ABCHeight.Digits

open OAI.NumberTheory.ABC.DigitTransport Real

def exponent (s : ℝ) : ℝ := 72000000000000000000000000000000 * (s^48 + s^47) * packetScale s

def digits (s : ℕ) : ℕ := ⌈exp (exponent s)⌉₊

def cost (s : ℕ) : ℝ := gap s (digits s) ^ 200

theorem digit_iff {s k : ℕ} : digits s ≤ k ↔ exp (exponent s) ≤ (k : ℝ) :=
  Nat.ceil_le

private lemma degree {s : ℕ} (k : ℕ) {H : ℝ}
    (hs : 10^10 ≤ (s : ℝ)) (h : (s : ℝ)^4 ≤ H) :
    ∃ q T : ℕ, H^3 ≤ q ∧ (q : ℝ) ≤ H^4 ∧
      (T : ℝ) = 1 / (12000 * (s : ℝ)) * (k : ℝ)^2 * q := by
  let n := ⌈H^3⌉₊
  have s1 : 1 ≤ (s : ℝ) := by linarith only [hs]
  have H1 : 1 ≤ H := (one_le_pow₀ s1).trans h
  have H3 := one_le_pow₀ (n := 3) H1
  have hn : (n : ℝ) ≤ 2 * H^3 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans H3)).le.trans (by linarith only [H3])
  refine ⟨12000 * s * n, k ^ 2 * n, ?_, ?_, ?_⟩
  · push_cast
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) s1))
  · push_cast
    have hh : 24000 * (s : ℝ) ≤ H := by
      refine le_trans ?_ ((pow_le_pow_right₀ s1 (by decide : 2 ≤ 4)).trans h)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (Nat.cast_nonneg _)
    calc
      _ ≤ 12000 * (s : ℝ) * (2 * H^3) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = 24000 * (s : ℝ) * H^3 := by ring
      _ ≤ _ := by rw [pow_succ' H 3]; exact mul_le_mul_of_nonneg_right hh (zero_le_one.trans H3)
  · have : (s : ℝ) ≠ 0 := (zero_lt_one.trans_le s1).ne'
    push_cast
    field_simp

def tunedExponent (s w : ℝ) : ℝ :=
  72000000000000000000000000000000 * (s^42+s^41) * w^6 * packetScale s

def tunedDigits (s : ℕ) (w : ℝ) : ℕ := ⌈exp (tunedExponent s w)⌉₊
def tunedCost (s : ℕ) (w : ℝ) : ℝ := gap s (tunedDigits s w) ^ 200

/-- At fixed s and W the least allowed digit count suffices for every H above cost s. -/
theorem realize_at {s : ℕ} {H w : ℝ} (hw : 100 ≤ w) (hws : w ≤ (s:ℝ)) (hs : (10:ℝ)^10 ≤ s)
    (hH : tunedCost s w ≤ H) : ∃ P : Params, P.H = H ∧ P.s = s ∧ P.W = w := by
  let k := tunedDigits s w
  let X := exp (log H / 1000)
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hk : exp (tunedExponent s w) ≤ (k:ℝ) := Nat.le_ceil _
  have hp : 0 < H := (pow_pos (gap_pos _ _) _).trans_le hH
  have he : H = X^1000 := by
    unfold X
    rw [← exp_nat_mul, Nat.cast_ofNat, show (1000:ℝ)*(log H / 1000) = log H by ring,
      exp_log hp]
  have xp : 0 < X := exp_pos _
  have hx : gap s k ≤ X^5 := by
    apply (pow_le_pow_iff_left₀ (gap_pos s k).le (pow_pos xp _).le (by decide : 200 ≠ 0)).mp
    rw [←pow_mul]
    exact hH.trans_eq he
  have le_exp (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  have sk : (s:ℝ)^4 ≤ k := by
    refine le_trans ?_ ((le_exp _).trans hk)
    have hw1 : 1 ≤ w := by linarith only [hw]
    unfold tunedExponent
    refine le_trans (pow_le_pow_right₀ hs1 (by decide : 4 ≤ 42)) ?_
    refine le_trans (b := ((s:ℝ)^42 + (s:ℝ)^41)) (le_add_of_nonneg_right (by positivity)) ?_
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (packetScale_one _))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw1))
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hk1 := (one_le_pow₀ (n := 4) hs1).trans sk
  have kx : (k:ℝ) ≤ X :=
    (le_self_pow₀ hk1 (by decide : 2 ≠ 0)).trans ((le_exp _).trans (base_of_gap hs1 xp hx))
  have xh : X ≤ H := he.symm ▸ le_self_pow₀ (hk1.trans kx) (by decide)
  obtain ⟨q,T,hlo,hhi,ht⟩ := degree (width s k) hs (sk.trans (kx.trans xh))
  exact ⟨⟨s,k,H,X,q,T,hs,w,hw,hws,hk,xp,hx,he,hlo,hhi,ht⟩, rfl, rfl,rfl⟩

theorem tuned_eq (s : ℕ) : tunedCost s s = cost s := by
  have he : tunedExponent s s = exponent s := by unfold tunedExponent exponent; ring
  unfold tunedCost cost tunedDigits digits
  rw [he]

theorem realize_standard {s : ℕ} {H : ℝ} (hs : (10:ℝ)^10 ≤ s)
    (hH : cost s ≤ H) : ∃ P : Params, P.H = H ∧ P.s = s ∧ P.W = s :=
  realize_at (by linarith only [hs]) le_rfl hs (by rwa [tuned_eq])

theorem realize {s : ℕ} {H : ℝ} (hs : (10:ℝ)^10 ≤ s)
    (hH : cost s ≤ H) : ∃ P : Params, P.H = H ∧ P.s = s := by
  obtain ⟨P,hP,hPs,_⟩ := realize_standard hs hH
  exact ⟨P,hP,hPs⟩

theorem feasible_iff {s : ℕ} {H : ℝ} (hs : (10:ℝ)^10 ≤ s) :
    (∃ P : Params, P.H = H ∧ P.s = s ∧ P.W = s) ↔ cost s ≤ H := by
  refine ⟨?_, realize_standard hs⟩
  rintro ⟨P,rfl,rfl,hw⟩
  have hk : digits P.s ≤ P.k := digit_iff.mpr (by
    have g := P.k_lo
    rw [hw] at g
    unfold exponent
    convert g using 2
    ring)
  have he := (gap_mono P.s hk).trans P.X_lo
  have h := pow_le_pow_left₀ (gap_pos _ _).le he 200
  rw [←pow_mul] at h
  exact h.trans_eq P.H_eq.symm

#print axioms feasible_iff

end ABCHeight.Digits
