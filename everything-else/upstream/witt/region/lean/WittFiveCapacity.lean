import WittExactDigits
import WittFirstStair

/-!
# A capacity gap on each shifted face

A displacement v beyond y must pay for a missing top coordinate. The
term p*y in that bill is retained here. The radix steps are ordered by
decreasing place, so every intermediate displacement remains controlled.
-/

namespace ABCHeight.WittArc

variable {p T : ℕ} [Fact p.Prime]

theorem reach_by_digit_steps (e : ℕ) {P : ℕ → Prop} (h0 : P 0)
    (step : ∀ a b, a ≤ b → p*(b-a) ≤ p^e → ¬ p ∣ T.choose b → P a → P b) :
    (¬ p ∣ T.choose (T%p^e)) ∧ P (T%p^e) := by
  have hp := (Fact.out : p.Prime)
  induction e generalizing T P with
  | zero =>
    rw [pow_zero,Nat.mod_one,Nat.choose_zero_right]
    exact ⟨hp.not_dvd_one,h0⟩
  | succ e ih =>
    let q := T/p%p^e
    have grow : ∀ a b, a ≤ b → p*(b-a) ≤ p^e →
        ¬ p ∣ (T/p).choose b → P (p*a) → P (p*b) := by
      intro a b hab hc hd ha
      apply step _ _ (Nat.mul_le_mul_left _ hab) _ _ ha
      · rw [← Nat.mul_sub,pow_succ']
        exact Nat.mul_le_mul_left _ hc
      · simpa only [zero_add] using binomial_digit (T := T) hd (Nat.zero_le _)
    obtain ⟨hq,hb⟩ := ih (T := T/p) (P := fun a => P (p*a)) (by simpa) grow
    have small (r : ℕ) (hr : r ≤ T%p) : P (r+p*q) := by
      induction r with
      | zero => rw [zero_add]; exact hb
      | succ r ihr =>
        refine step _ _ (by omega) ?_ (binomial_digit hq hr) (ihr (by omega))
        rw [show r+1+p*q-(r+p*q)=1 by omega, mul_one]
        exact Nat.le_self_pow (by omega) p
    have he : T%p^(e+1) = T%p+p*q := by
      rw [← Nat.mod_add_div (T%p^(e+1)) p,pow_succ',Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod]
    rw [he]
    exact ⟨binomial_digit hq le_rfl,small _ le_rfl⟩


open Finset Polynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i x y e : ℕ} {Q : MP k} {z d : Exp}

lemma Flag.hasse_cut_gap (F : Flag p h n m Q z N i d) (hh : 0 < h)
    (gap : StretchGapAt k p h Q z N)
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hD : Index p i d = (h+1)*(p^h*z h)+p*y)
    {D : ℕ} (hsmall : lowerCapacity p h (p*(x+y+D+p^e)) < p^h+p*y) :
    x+tailWt p d%p^(e+1) ≤ y ∧
    ∀ u ∈ endFace p N (residueIndex p Q z) (chart p h Q) i d,
      x+tailWt p d%p^(e+1)+deltaFace d u ≤ x+y+D+p^e →
        x+tailWt p d%p^(e+1)+deltaFace d u ≤ y := by
  let S := endFace p N (residueIndex p Q z) (chart p h Q) i d
  let T := tailWt p d
  have hp := (Fact.out : p.Prime)
  have short (u : EndTerm) (hu : u ∈ S) (b : ℕ) (hb : ¬ p ∣ T.choose b)
      (hs : x+deltaFace d u+b ≤ x+y+D+p^e) : x+deltaFace d u+b ≤ y := by
    obtain ⟨v,hv,hw⟩ := gap F (by omega) hi hD u hu b hb
    by_contra! hlt
    have hc := first_stair (D := (h+1)*(p^h*z h)+p*y) hv
      (by rw [mul_add]; omega) (by omega)
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt hp.pos) _)
    rw [Nat.add_sub_cancel_left] at hc
    exact hsmall.not_ge (hc.trans (lowerCapacity_mono _ _ (Nat.mul_le_mul_left _ hs)))
  have h0 : (⟨i,d⟩ : EndTerm) ∈ S := endFace_mem.mpr ⟨⟨F.lead.1,rfl⟩,rfl⟩
  have first (b : ℕ) (hb : ¬ p ∣ T.choose b) (hs : x+b ≤ x+y+D+p^e) : x+b ≤ y := by
    have := short _ h0 b hb
    simp only [deltaFace,Nat.sub_self,add_zero] at this
    exact this hs
  obtain ⟨hu,hy⟩ := reach_by_digit_steps (p := p) (T := T) (e+1)
    (P := fun a => x+a ≤ y)
    (first 0 (by rw [Nat.choose_zero_right]; exact hp.not_dvd_one) (by omega))
    (fun a b _ hstep hb ha => by
      rw [pow_succ'] at hstep
      have := Nat.le_of_mul_le_mul_left hstep hp.pos
      exact first b hb (by omega))
  refine ⟨hy, ?_⟩
  intro u hmem hlt
  rw [add_right_comm] at hlt ⊢
  exact short u hmem _ hu hlt

end ABCHeight.WittArc
