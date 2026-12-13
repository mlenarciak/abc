import Mathlib.Tactic

/-!
Scalar and polynomial inequalities for odd-step determinant heights.
The arithmetic polynomial pair represents (n - d √V)^(2j+1).
-/

namespace OddStepHeight

def poly (n d V : ℤ) : ℕ → ℤ × ℤ
  | 0 => (n, -d)
  | j + 1 =>
      let y := poly n d V j
      ((n^2+d^2*V)*y.1 - 2*n*d*V*y.2, (n^2+d^2*V)*y.2 - 2*n*d*y.1)

theorem at_one (n d V : ℤ) (j : ℕ) :
    V-1 ∣ (poly n d V j).1 + (poly n d V j).2 - (n-d)^(2*j+1) := by
  induction j with
  | zero => simp [poly, sub_eq_add_neg]
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(n-d)^2*k + d^2*((poly n d V j).1 + (poly n d V j).2) -
      2*n*d*(poly n d V j).2,?_⟩
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add,poly]
    dsimp
    linear_combination (n-d)^2 * hk

theorem poly_dvd {n d V G : ℤ} (hn : G ∣ n^2) (hv : G ∣ V) (j : ℕ) :
    n*G^j ∣ (poly n d V j).1 ∧ G^j ∣ (poly n d V j).2 := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hv
  induction j with
  | zero => simp [poly]
  | succ j ih =>
    obtain ⟨⟨c,hc⟩,⟨e,he⟩⟩ := ih
    rw [poly, pow_succ]
    dsimp
    rw [hc,he,hb]
    refine ⟨⟨(a+d^2*b)*c - 2*d*b*e,?_⟩, ⟨(a+d^2*b)*e-2*a*d*c,?_⟩⟩
    · linear_combination n*G^j*c*ha
    · linear_combination (e-2*d*c)*G^j*ha

theorem both_congruences {n d V Q : ℤ} {j : ℕ}
    (hv : Q^(2*j+1) ∣ V-1) (hc : Q ∣ n-d) :
    Q^(2*j+1) ∣ (poly n d V j).1 + (poly n d V j).2 ∧
    Q^(2*j+1) ∣ (poly n d V j).1 + V*(poly n d V j).2 := by
  have h := dvd_add (hv.trans (at_one n d V j)) (pow_dvd_pow_of_dvd hc (2*j+1))
  rw [sub_add_cancel] at h
  refine ⟨h, ?_⟩
  have hh := dvd_add h (dvd_mul_of_dvd_left hv (poly n d V j).2)
  rw [show (poly n d V j).1 + V*(poly n d V j).2 =
      (poly n d V j).1 + (poly n d V j).2 + (V-1)*(poly n d V j).2 by ring]
  exact hh

theorem companion {n d V G g : ℤ} (hn : G ∣ n^2) (hv : G ∣ V)
    (hn' : g ∣ n) (hv' : g ∣ V) (j : ℕ) :
    g*G^j ∣ (poly n d V j).1 + V*(poly n d V j).2 := by
  have h := poly_dvd (d := d) hn hv j
  exact dvd_add ((mul_dvd_mul_right hn' (G^j)).trans h.1) (mul_dvd_mul hv' h.2)

theorem active_gain {v e : ℕ} (h : e < 2*v) :
    e ≤ min v e + (e-1)/2 := by omega

/-- The gap left by either parity forces a long span on the other one.
Here the two coverage inequalities are hypotheses. -/
theorem crossing {t T a b μ r : ℝ} (hμ : 0 ≤ μ) (hr : μ ≤ r) (hr' : r ≤ 1/2)
    (ht : 1/2 + min a (1/2) ≤ t) (hT : 1/2 + min b (1/2) ≤ T) (hb : b ≤ t)
    (ha : 0 ≤ a) (hm : μ*a ≤ 1/2) (htT : t ≤ T) :
    1/2 + μ * max a b ≤ (1-r)*t + r*T := by
  rcases le_total b a with h|h
  · rw [max_eq_left h]
    have hu : μ*a ≤ min a (1/2) := le_min (by nlinarith) hm
    nlinarith [mul_nonneg (hμ.trans hr) (sub_nonneg.mpr htT)]
  · rw [max_eq_right h]
    have hu : 0 ≤ b := ha.trans h
    have hu' : 1/2 ≤ t := by
      have hh : 0 ≤ min a (1/2) := le_min ha (by norm_num)
      linarith
    rcases le_total b (1/2) with e|e
    · rw [min_eq_left e] at hT
      nlinarith [mul_le_mul_of_nonneg_right hr hu,
        mul_le_mul_of_nonneg_left hT (hμ.trans hr),
        mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1-r by linarith)]
    · rw [min_eq_right e] at hT
      nlinarith [mul_le_mul_of_nonneg_right hr hu,
        mul_le_mul_of_nonneg_left hT (hμ.trans hr),
        mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-r by linarith),
        mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 1-2*r by linarith)]

theorem local_max {δ t T L r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : t ≤ T) (hL : 0 ≤ L) :
    ((1-r)*t + r*T)*L ≤
       |δ| * r + max (δ+T*L) (t*L) - max δ 0 := by
  have ha := le_max_left (δ+T*L) (t*L)
  have hb := le_max_right (δ+T*L) (t*L)
  rcases le_total δ 0 with h|h
  · rw [abs_of_nonpos h,max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left ha hr,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr')]
  · rw [abs_of_nonneg h,max_eq_left h]
    linarith only [ha,mul_nonneg h hr,
      mul_nonneg (sub_nonneg.mpr hr') (mul_nonneg (sub_nonneg.mpr ht) hL)]

/-- Closing inequality with the actual mass of primes using the later end. -/
theorem companion_end {a b μ w t : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hμ : μ ≤ 1) (hm : μ*a ≤ 1/2) (hwμ : w ≤ μ)
    (ht : 1/2 + min a (1/2) ≤ t) (hb : b ≤ t) :
    μ*a + w*(b-a-1/2) ≤ t-1/2 := by
  rcases le_total (b-a) (1/2) with h|h
  · have hu : μ*a ≤ min a (1/2) := le_min (by nlinarith) hm
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (hwμ.trans hμ)
      (show 0 ≤ b-a-1/2 by linarith)]

#print axioms both_congruences
#print axioms companion
#print axioms active_gain
#print axioms crossing
#print axioms local_max
#print axioms companion_end

end OddStepHeight
