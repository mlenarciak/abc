import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Sharp scalar parameter choices for the rational cyclic construction.
The matrix and the finite-field orthogonal bases are given in the text.
-/

namespace ABCHeight.Cyclic

open Real

noncomputable section

def target (z : ℝ) : ℝ := 16/15 * (1+20/z)

theorem dense (k : ℝ) (hk : 3 ≤ k) {δ : ℝ} (hd : 0 < δ) :
    ∃ e a : ℕ, 1 ≤ a ∧ 2*a ≤ 2^e ∧
       k - δ < (2:ℝ)^e / a ∧ (2:ℝ)^e / a < k := by
  have hk0 : 0 < k := by linarith
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (max 6 (k^2 / δ)) (by norm_num : (1:ℝ)<2)
  have he6 := (max_lt_iff.mp he).1
  have heδ := (div_lt_iff₀ hd).mp (max_lt_iff.mp he).2
  let b := (2:ℝ)^e
  let a := ⌊b/k⌋₊+1
  have ha : 1 ≤ a := by unfold a; omega
  have hr : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have h0 : 0 < (a:ℝ) := by linarith
  have hbk : b/k < (a:ℝ) := by simpa [a] using Nat.lt_floor_add_one (b/k)
  have hkb := (div_lt_iff₀ hk0).mp hbk
  have hal : (a:ℝ) ≤ b/k+1 := by
    simpa [a] using add_le_add_left (Nat.floor_le (show 0 ≤ b/k by unfold b; positivity)) 1
  have hal' := (le_div_iff₀ hk0).mp ((sub_le_iff_le_add).mpr hal)
  have he' : 6 < b := he6
  have hδa : k < (a:ℝ) * δ := by
    apply lt_of_mul_lt_mul_right _ hk0.le
    have := mul_lt_mul_of_pos_right hkb hd
    change k^2 < b * δ at heδ
    linarith
  refine ⟨e,a,ha,?_,(lt_div_iff₀ h0).mpr ?_, (div_lt_iff₀ h0).mpr ?_⟩
  · have hba : 2*(a:ℝ) ≤ b := by nlinarith
    unfold b at hba
    exact_mod_cast hba
  · change (k - δ) * (a:ℝ) < b
    linarith
  · change b < k * (a:ℝ)
    linarith

/-- An exponent h is legal for the cyclic rank model. b=2^e, t=2^u,
q=t^15 b^8. The next three lines are the log-dimension constraint,
the entry-height constraint and the exact log-error. -/
def Legal (z : ℝ) (e a u : ℕ) (h : ℝ) : Prop :=
  e ≤ u ∧ 0 < u ∧ 16 ≤ z*h ∧
  (2*e + 4*(a:ℝ)*u)*log 2 ≤ z*h/8 ∧
  (((2:ℝ)^e-a)*(15*u+8*e)-a*u)*log 2 ≤ 10*h ∧
  (a:ℝ)*(16*u+8*e)*log 2 = z*h/2

theorem scalar_fit {z : ℝ} (hz : 0 < z) {e a : ℕ} (ha : 1 ≤ a)
    (hlt : (2:ℝ)^e / a < target z) (H : ℝ) :
    ∃ (u : ℕ) (h : ℝ), H ≤ h ∧ Legal z e a u h := by
  have ha1 : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have ha0 : 0 < (a:ℝ) := by linarith
  let δ := (16 * ((a:ℝ) * (z+20)) - 15*z*2^e)
  have hδ : 0 < δ := by
    unfold target at hlt
    field_simp at hlt
    unfold δ
    linarith
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have lpos : 0 < log 2 := by linarith
  let c := (8*(e:ℝ)*(z*2^e-(a:ℝ)*(z+20)))
  obtain ⟨u,hu⟩ := exists_nat_gt (max (max (e:ℝ) (H*z)) (c/δ))
  obtain ⟨hleft,hright⟩ := max_lt_iff.mp hu
  obtain ⟨he,hH⟩ := max_lt_iff.mp hleft
  have he' : e < u := by exact_mod_cast he
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  let f := (a:ℝ)*(16*u+8*e)*log 2
  have hf : 8*(u:ℝ) ≤ f := by
    have hu0 : 0 ≤ (u:ℝ) := by positivity
    have hL : 16*(u:ℝ) ≤ (a:ℝ)*(16*u+8*e) :=
      le_trans (by linarith : 16*(u:ℝ) ≤ 16*u + 8*e)
        (le_mul_of_one_le_left (by positivity) ha1)
    have := mul_le_mul hL h2 (by norm_num) (by positivity)
    unfold f
    linarith
  have hid : z * (2*f/z) = 2*f := by field_simp
  refine ⟨u,2*f/z,(le_div_iff₀ hz).mpr (by linarith),he'.le,by omega,?_,?_,?_,?_⟩
  · rw [hid]
    linarith
  · rw [hid]
    unfold f
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg (α:=ℝ) e)) lpos.le
    linarith
  · have huc := (div_lt_iff₀ hδ).mp hright
    unfold c δ at huc
    apply le_of_mul_le_mul_right _ hz
    unfold f
    rw [mul_assoc (10:ℝ), div_mul_cancel₀ _ hz.ne']
    linarith only [mul_lt_mul_of_pos_right huc lpos]
  · rw [hid]
    change f = _
    ring

theorem sharp_scalars {z δ : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hd : 0 < δ)
    (H : ℝ) :
    ∃ (e a u : ℕ) (h : ℝ), 1 ≤ a ∧ 2*a ≤ 2^e ∧ H ≤ h ∧ Legal z e a u h ∧
       target z - δ < (2:ℝ)^e / a ∧ (2:ℝ)^e / a < target z := by
  have hk : 3 ≤ target z := by unfold target; field_simp; linarith
  obtain ⟨e,a,ha,hle,hlo,hhi⟩ := dense (target z) hk hd
  obtain ⟨u,h,hH,hlegal⟩ := scalar_fit hz ha hhi H
  exact ⟨e,a,u,h,ha,hle,hH,hlegal,hlo,hhi⟩

#print axioms sharp_scalars

end

end ABCHeight.Cyclic
