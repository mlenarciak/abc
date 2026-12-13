import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas

/-!
The half-integral valuation case in a step-two interpolation determinant.
All arithmetic works over integers of either sign.
-/

namespace TwistedHalfHeight

def form (v n d : ℤ) := v*(2*n*d-d^2)-n^2

theorem form_ne {v n d : ℤ} (hv : 1 < v) (hd : d ≠ 0) : form v n d ≠ 0 := by
  intro h
  have he : (n-v*d)^2 = v*(v-1)*d^2 := by
    unfold form at h
    linear_combination -h
  have hs : IsSquare ((v*(v-1) : ℤ) : ℚ) := by
    refine ⟨((n-v*d:ℤ):ℚ)/(d:ℚ),?_⟩
    rw [← sq,div_pow,← Int.cast_pow,he]
    push_cast
    field_simp
  obtain ⟨a,ha⟩ := Rat.isSquare_intCast_iff.mp hs
  have h1 : |a| ≤ v-1 ∨ v ≤ |a| := by omega
  rcases h1 with h1|h1
  · have H := mul_self_le_mul_self (abs_nonneg _) h1
    rw [← sq,sq_abs] at H
    nlinarith
  · have H := mul_self_le_mul_self (show 0 ≤ v by omega) h1
    rw [← sq |a|,sq_abs] at H
    nlinarith

theorem form_dvd {v Q g n d : ℤ} (hv : Q^2 ∣ v-1) (hc : Q ∣ n-d)
    (hg : g ∣ v) (hn : g ∣ n^2) :
    Q^2*g ∣ form v n d := by
  have hq : Q^2 ∣ form v n d := by
    rw [show form v n d = (v-1)*(2*n*d-d^2)-(n-d)^2 by unfold form; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv _) (pow_dvd_pow_of_dvd hc 2)
  have hg' : g ∣ form v n d := dvd_sub (dvd_mul_of_dvd_left hg _) hn
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hg
  have hcp : IsCoprime (Q^2) g := by
    refine ⟨-a,b,?_⟩
    linear_combination ha - hb
  exact hcp.mul_dvd hq hg'

theorem form_bound {v n d : ℤ} (hv : 1 < v) (h1 : |d| ≤ |n|) (h2 : |n| ≤ v*|d|) :
    |form v n d| ≤ 4*v*|n| * |d| := by
  calc
    _ ≤ |v*(2*n*d-d^2)| + |n^2| := abs_sub _ _
    _ ≤ v*(|2*n*d| + |d^2|) + |n^2| := by
      rw [abs_mul,abs_of_pos (show 0 < v by omega)]
      gcongr
      exact abs_sub _ _
    _ = v*(2*|n| * |d| + |d|^2) + |n|^2 := by rw [abs_mul,abs_mul,abs_pow,abs_pow]; norm_num
    _ ≤ 4*v*|n| * |d| := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg d))
        (show 0 ≤ v by omega)
      linarith only [h,mul_le_mul_of_nonneg_left h2 (abs_nonneg n)]

/-- Q² gcd(n²,v) costs at most 4v times the product of the two heights. -/
theorem gcd_height {v Q g n d : ℤ} (hv : 1 < v) (hq : Q^2 ∣ v-1) (hc : Q ∣ n-d)
    (hg : g ∣ v) (hn : g ∣ n^2) (hn0 : n ≠ 0) (hd0 : d ≠ 0) :
    Q^2*g ≤ 4*v*|n| * |d| := by
  have hv0 : 0 < v := by omega
  have hQ : Q^2 ≤ v := (Int.le_of_dvd (show 0 < v-1 by omega) hq).trans (by omega)
  rcases le_total |d| |n| with h1|h1
  · rcases le_total |n| (v*|d|) with h2|h2
    · have h := form_dvd hq hc hg hn
      have hl : Q^2*g ≤ |form v n d| :=
        Int.le_of_dvd (abs_pos.mpr (form_ne hv hd0)) ((dvd_abs _ _).mpr h)
      exact hl.trans (form_bound hv h1 h2)
    · have hgv := Int.le_of_dvd hv0 hg
      have hd : 1 ≤ |d| := abs_pos.mpr hd0
      have hn' := (le_mul_of_one_le_right hv0.le hd).trans h2
      calc
        _ ≤ Q^2*v := mul_le_mul_of_nonneg_left hgv (sq_nonneg _)
        _ ≤ 4*v*|n| * |d| := by
          calc
            _ ≤ (4*v*|n|)*1 := by rw [mul_one]; gcongr; omega
            _ ≤ _ := by gcongr
  · have hgn := Int.le_of_dvd (sq_pos_of_ne_zero hn0) hn
    calc
      _ ≤ Q^2*n^2 := mul_le_mul_of_nonneg_left hgn (sq_nonneg _)
      _ = Q^2*|n| * |n| := by rw [mul_assoc,← sq,sq_abs]
      _ ≤ 4*v*|n| * |d| := by gcongr; omega

/-- Lower bound with the archimedean ratio retained, in logarithmic variables.
Here x=log|n|, y=log|d|, L=log √v, u=log gcd(n²,v), P=log Q. -/
theorem logarithmic_bound {x y L u P : ℝ} (h : 2*P+u ≤ 2*Real.log 2+2*L+x+y) :
    P - Real.log 2 - L/2 + |x-(y+L)|/2 ≤ max x (y+L) - u/2 := by
  rcases le_total x (y+L) with e | e
  · rw [max_eq_right e,abs_of_nonpos (sub_nonpos.mpr e)]
    linarith
  · rw [max_eq_left e,abs_of_nonneg (sub_nonneg.mpr e)]
    linarith

/-- At step two the consecutive endpoint weights telescope exactly. -/
theorem width {m : ℤ} (hm : 0 < m) (j : ℤ) :
    ⌈((m:ℝ)+2)*(j+m)/m⌉ - ⌈((m:ℝ)+2)*j/m⌉ = m+2 := by
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show ((m:ℝ)+2)*(j+m)/m = ((m:ℝ)+2)*j/m+((m+2:ℤ):ℝ) by
        push_cast; field_simp,Int.ceil_add_intCast]
  omega

/-- Same-parity end intervals. -/
theorem rational_end {P H a t T L μ : ℝ}
    (hL : P ≤ L) (hp : 0 ≤ L) (hμ : μ ≤ 1/2) (ha : 0 ≤ a)
    (ht : 1+a-t ≤ T) (h0 : (T-μ*a)*L ≤ H) (h1 : P+(t-μ*a)*L ≤ H) : P ≤ H := by
  rcases le_total (μ*a) t with h|h
  · linarith only [h1,mul_nonneg (sub_nonneg.mpr h) hp]
  · have hb : 1 ≤ T-μ*a := by nlinarith
    exact hL.trans ((le_mul_of_one_le_left hp hb).trans h0)

/-- Opposite-parity end intervals. The hypotheses hroot and hpair are the
arithmetic and local maximum bounds respectively. -/
theorem quadratic_end {P H h a t T L μ Δ : ℝ}
    (hp : 0 ≤ L) (hμ : μ ≤ 1/2) (ha : 0 ≤ a) (ht : 1+a-t ≤ T)
    (hroot : P-L/2+|Δ|/2 ≤ h)
    (hpair : h+max (Δ+T*L) (t*L)-max Δ 0-μ*a*L ≤ H) : P ≤ H := by
  have hma : μ*a ≤ a/2 := by nlinarith
  have hgap : μ*a*L ≤ (T+t-1)/2*L := mul_le_mul_of_nonneg_right (by linarith) hp
  have hd : max Δ 0 = (Δ+|Δ|)/2 := by
    rcases le_total Δ 0 with e|e
    · rw [max_eq_right e,abs_of_nonpos e]; ring
    · rw [max_eq_left e,abs_of_nonneg e]; ring
  rw [hd] at hpair
  linarith only [hroot,hpair,hgap,le_max_left (Δ+T*L) (t*L),le_max_right (Δ+T*L) (t*L)]

#print axioms gcd_height
#print axioms logarithmic_bound
#print axioms width
#print axioms rational_end
#print axioms quadratic_end

end TwistedHalfHeight
