module

public import FilRepair
public import FilOffset

/-!
Numerical lemmas for the padded folded representatives. All coordinates
are controlled by a common log bound, independently of their weight.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real
open scoped Pointwise
open OAI.NumberTheory.ABC.Transport.BoxAux (Scales)
open OAI.NumberTheory.ABC.Transport (wordLength Match)

variable {s ℓ : ℕ} {V W U : ℝ} {a b : Mask s}

def Tiny (W : ℝ) (x : Mask s) : Prop :=
  ∀ i, |((entry x i : ℤ):ℝ)| ≤ exp W

theorem Tiny.mono (h : Tiny V a) (hv : V ≤ W) : Tiny W a :=
  fun i => (h i).trans (exp_le_exp.mpr hv)

theorem Tiny.z (h : Tiny V a) : |(a.z:ℝ)| ≤ exp V := h none

theorem Tiny.size (h : Tiny V a) (hv : 0 ≤ V) : Size V 0 a.col := by
  intro i
  exact (h (some i)).trans (exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]))

theorem Tiny.weaken (h : Tiny W a) (hv : 0 ≤ V) : Size V W a.col := by
  intro i
  exact (h (some i)).trans (exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))

theorem Tiny.mul (ha : Tiny V a) (hb : Tiny W b) (hv : 0 ≤ V) (hw : 0 ≤ W) :
    Tiny (V+s*V+W+s^2+s+2) (a*b) := by
  intro i
  cases i with
  | none =>
    simp only [entry,z_mul,Int.cast_add]
    refine (abs_add_le ..).trans ?_
    have h₁ := ha.z.trans (exp_le_exp.mpr (show V ≤ V+W from le_add_of_nonneg_right hw))
    have h₂ := hb.z.trans (exp_le_exp.mpr (show W ≤ V+W from le_add_of_nonneg_left hv))
    refine (add_le_add h₁ h₂).trans ?_
    rw [← mul_two]
    have h₃ := mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [add_one_le_exp (1:ℝ)])
      (exp_pos (V+W)).le
    rw [← exp_add] at h₃
    exact h₃.trans (exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) s]))
  | some i =>
    have hh := (hb.weaken hv).move ha.z hv
    have hg := (ha.size hv).mono (show 0 ≤ W+s^2+s+1 from by positivity)
    refine ((hg.add hh) i).trans (exp_le_exp.mpr ?_)
    have hi : (i.val:ℝ)+1 ≤ s := by exact_mod_cast i.isLt
    nlinarith only [mul_le_mul_of_nonneg_right hi hv,hv]

theorem Tiny.pair (ha : Tiny V a) (hb : Tiny V b) (hv : 0 ≤ V) :
    Tiny (V+s*V+s^2+s+2) (a⁻¹*b) := by
  intro i
  cases i with
  | none =>
    simp only [entry,z_mul,z_inv,Int.cast_add,Int.cast_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    refine (add_le_add ha.z hb.z).trans ?_
    rw [← mul_two]
    have h₃ := mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [add_one_le_exp (1:ℝ)])
      (exp_pos V).le
    rw [← exp_add] at h₃
    exact h₃.trans (exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) s]))
  | some i =>
    have he : (a⁻¹*b).col = shift (-a.z) (-a.col+b.col) := by
      rw [shift_add_vec,shift_neg_vec]
      rfl
    have hh := ((ha.size hv).neg.add (hb.size hv)).move
      (show |((-a.z:ℤ):ℝ)| ≤ exp V from by simpa using ha.z) hv
    rw [entry,he]
    refine (hh i).trans (exp_le_exp.mpr ?_)
    have hi : (i.val:ℝ)+1 ≤ s := by exact_mod_cast i.isLt
    nlinarith only [mul_le_mul_of_nonneg_right hi hv,hv]

theorem Tiny.stable {L : ℝ} (hs : 1000 ≤ s) (hL : (s:ℝ)^4 ≤ L)
    (ha : Tiny V a) (hv : V ≤ L/2) :
    Match (fun g : Box s L => g.val * a) Box.val (exp (-L/(16*s))) := by
  have sc := Scales.of_ge hs hL
  have he : V ≤ L + -2*(L/(8*s)) := by linarith only [hv,sc.large_gap,sc.d_nonneg]
  rw [show -L/(16*(s:ℝ)) = -((L/(8*s))/2) by ring]
  apply Box.match_right sc sc.L_nonneg
  constructor
  · intro i
    have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) sc.L_nonneg
    exact (ha (some i)).trans (exp_le_exp.mpr (by nlinarith only [he,hp]))
  · exact ha.z.trans (exp_le_exp.mpr he)

theorem weight_le (hs : 1 ≤ s) (i : Dim s) : weight i ≤ s := by
  cases i with
  | none => exact hs
  | some i => exact i.isLt

variable [NeZero s]

theorem Tiny.central {z : ℤ} (hz : |(z:ℝ)| ≤ exp W) :
    Tiny W (center s z) := by
  rintro (_|i)
  · change |((0:ℤ):ℝ)| ≤ _
    simp; positivity
  · change |(spike (top s) z i:ℝ)| ≤ _
    rw [spike]
    split
    · exact hz
    · simp; positivity

theorem Tiny.simple (i : Fin s) {z : ℤ} (hz : |(z:ℝ)| ≤ exp W) :
    Tiny W (Filiform.simple i z) := by
  unfold Filiform.simple
  split
  · rintro (_|j)
    · change |((0:ℤ):ℝ)| ≤ _
      simp; positivity
    · change |(spike 0 z j:ℝ)| ≤ _
      rw [spike]
      split
      · exact hz
      · simp; positivity
  · rintro (_|j)
    · exact hz
    · change |((0:ℤ):ℝ)| ≤ _
      simp; positivity

theorem Tiny.word (ha : Tiny U (a⁻¹*b)) (hp : ℓ.Prime) (hs : s < ℓ)
    (hg : red s ℓ a = red s ℓ b)
    (hu : 0 ≤ U) (hl : (ℓ:ℝ) ≤ exp U) (hw : repairMax s U ≤ W) :
    a⁻¹*b ∈ letters s ℓ W W ^ wordLength s :=
  repair_word hp hs hu hl hw (red_pair hp (le_of_lt hs) hg) (ha.size hu) ha.z

#print axioms Tiny.word
end ABCHeight.Filiform
