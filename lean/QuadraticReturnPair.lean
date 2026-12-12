import Mathlib.Tactic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
Real embeddings of an order with a unit of norm minus one.
The condition GeneratesNormOne says precisely that the norm-one
maximal-order units are the signed even powers of the displayed unit.
-/

namespace QuadraticReturn

def Pair (t x y : ℝ) : Prop :=
  ∃ (u w : ℤ), x = u+w*t ∧ y = u-w*t

def RationalPair (t x y : ℝ) : Prop :=
  ∃ (d : ℤ), d ≠ 0 ∧ Pair t (d*x) (d*y)

def GeneratesNormOne (t e f : ℝ) : Prop :=
  ∀ x y : ℝ, RationalPair t x y → IsIntegral ℤ x → IsIntegral ℤ y →
    x*y = 1 → ∃ j : ℤ, (x = e^(2*j) ∧ y = f^(2*j)) ∨ (x = -e^(2*j) ∧ y = -f^(2*j))

variable {m : ℤ} {t e f x y u v : ℝ}

theorem Pair.mul (h : Pair t x y) (ht : t^2 = (m:ℝ))
    (h' : Pair t u v) : Pair t (x*u) (y*v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := h'
  refine ⟨a*c+m*b*d,a*d+b*c,?_,?_⟩ <;> push_cast <;> rw [← ht] <;> ring

theorem Pair.pow (h : Pair t x y) (ht : t^2 = (m:ℝ)) (k : ℕ) :
    Pair t (x^k) (y^k) := by
  induction k with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ k ih => simpa only [pow_succ] using ih.mul ht h

theorem Pair.zpow (he : Pair t e f) (ht : t^2 = (m:ℝ))
    (hu : e*f = -1) (j : ℤ) : Pair t (e^j) (f^j) := by
  have hei : e⁻¹ = -f := inv_eq_of_mul_eq_one_right (by rw [mul_neg, hu, neg_neg])
  have hfi : f⁻¹ = -e := inv_eq_of_mul_eq_one_right (by rw [mul_neg, mul_comm, hu, neg_neg])
  have hi : Pair t e⁻¹ f⁻¹ := by
    obtain ⟨a,b,ha,hb⟩ := he
    rw [hei,hfi,ha,hb]
    exact ⟨-a,b,by push_cast; ring,by push_cast; ring⟩
  cases j with
  | ofNat n => simpa using he.pow ht n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by rfl, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, ← inv_pow, ← inv_pow]
    exact hi.pow ht _

theorem Pair.integral (h : Pair t x y) (ht : t^2 = (m:ℝ)) :
    IsIntegral ℤ x ∧ IsIntegral ℤ y := by
  have hi : IsIntegral ℤ t := IsIntegral.of_pow (n:=2) (by decide)
    (by rw [ht]; exact isIntegral_intCast m)
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨(isIntegral_intCast _).add ((isIntegral_intCast _).mul hi),
    (isIntegral_intCast _).sub ((isIntegral_intCast _).mul hi)⟩

theorem Pair.ratio (h : Pair t x y) (ht : t^2 = (m:ℝ))
    (hx : x ≠ 0) (hy : y ≠ 0) : RationalPair t (x/y) (y/x) := by
  obtain ⟨a,b,ha,hb⟩ := h
  have hn : ((a^2 - m*b^2 : ℤ):ℝ) = x*y := by
    rw [ha,hb]
    push_cast
    rw [← ht]
    ring
  have hn0 : a^2 - m*b^2 ≠ 0 := by
    exact_mod_cast (show ((a^2 - m*b^2 : ℤ):ℝ) ≠ 0 by rw [hn]; exact mul_ne_zero hx hy)
  refine ⟨_,hn0,?_⟩
  rw [hn,show x*y*(x/y) = x^2 by field_simp,show x*y*(y/x) = y^2 by field_simp]
  exact Pair.pow (t:=t) ⟨a,b,ha,hb⟩ ht 2

theorem ratio_power (he : Pair t e f) (ht : t^2 = (m:ℝ)) (hu : e*f = -1)
    (h : Pair t x y) (hx : x ≠ 0) (hy : y ≠ 0) (hg : GeneratesNormOne t e f)
    {k : ℕ} (hk : 0 < k) {j : ℤ} (hc : x^k*e^j = y^k*f^j) :
    ∃ i : ℤ, x/y = e^(2*i) ∨ x/y = -e^(2*i) := by
  have he0 : e ≠ 0 := left_ne_zero_of_mul (hu ▸ (by norm_num : (-1:ℝ) ≠ 0))
  have hf0 : f ≠ 0 := right_ne_zero_of_mul (hu ▸ (by norm_num : (-1:ℝ) ≠ 0))
  obtain ⟨ej,fj⟩ := (he.zpow ht hu j).integral ht
  obtain ⟨ei,fi⟩ := (he.zpow ht hu (-j)).integral ht
  have hx' : IsIntegral ℤ (x/y) := by
    apply IsIntegral.of_pow hk
    rw [div_pow,show x^k/y^k = f^j*e^(-j) by
      rw [zpow_neg]
      field_simp
      linarith only [hc]]
    exact fj.mul ei
  have hy' : IsIntegral ℤ (y/x) := by
    apply IsIntegral.of_pow hk
    rw [div_pow,show y^k/x^k = e^j*f^(-j) by
      rw [zpow_neg]
      field_simp
      linarith only [hc]]
    exact ej.mul fi
  obtain ⟨i,hi⟩ := hg (x/y) (y/x) (h.ratio ht hx hy) hx' hy' (by field_simp)
  exact ⟨i, hi.imp And.left And.left⟩

def Primitive (t x y : ℝ) : Prop :=
  ∃ (a b : ℤ), IsCoprime a b ∧ x = a+b*t ∧ y = a-b*t

theorem Primitive.pair (h : Primitive t x y) : Pair t x y := by
  obtain ⟨a,b,_,ha,hb⟩ := h
  exact ⟨a,b,ha,hb⟩

theorem Primitive.scalar (h : Primitive t x y) (ht : 0 < t)
    {d : ℤ} (h' : Pair t u v) (hx : x = d*u) (hy : y = d*v) :
    |(d:ℝ)| = 1 := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  obtain ⟨c,w,hc,hw⟩ := h'
  rw [hc] at hx
  rw [hw] at hy
  have ha' : a = d*c := by
    exact_mod_cast (show (a:ℝ) = d*c by linarith)
  have hb' : b = d*w := by
    have hh : (b:ℝ)*t = d*w*t := by linarith
    exact_mod_cast mul_right_cancel₀ ht.ne' hh
  have hd : IsUnit d := hab.isUnit_of_dvd' ⟨c,ha'⟩ ⟨w,hb'⟩
  rcases Int.isUnit_iff.mp hd with h1|h1 <;> rw [h1] <;> norm_num

theorem Pair.small (h : Pair t x y) (ht : 0 < t) (hn : |x*y| < t^2)
    (hxy : x = y ∨ x = -y) : ∃ a : ℤ, x = a ∧ y = a := by
  obtain ⟨a,b,ha,hb⟩ := h
  have hz : b = 0 := by
    by_contra hb0
    have hb' : 1 ≤ (b:ℝ)^2 := by
      exact_mod_cast (show (1:ℤ) ≤ b^2 by
        rcases lt_or_gt_of_ne hb0 with h|h <;> nlinarith)
    rcases hxy with hh|hh
    · have hbt : (b:ℝ)*t = 0 := by linarith
      exact (mul_ne_zero (by exact_mod_cast hb0) ht.ne') hbt
    · have haa : (a:ℝ) = 0 := by linarith
      rw [ha,hb,haa,zero_add,zero_sub,mul_neg,← sq,mul_pow,abs_neg,
        abs_of_nonneg (by positivity)] at hn
      nlinarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg t)]
  exact ⟨a,by simpa [hz] using ha,by simpa [hz] using hb⟩

theorem abs_zpow_mul (hu : e*f = -1) (j : ℤ) :
    |e^j| * |f^j| = 1 := by
  rw [← abs_mul,← mul_zpow, hu, abs_zpow]
  simp

/-- No positive power of a primitive element with norm strictly
between one and the radicand becomes rational after any unit shift. -/
theorem no_return (he : Pair t e f) (ht : t^2 = (m:ℝ)) (ht0 : 0 < t)
    (hu : e*f = -1) (hg : GeneratesNormOne t e f) (h : Primitive t x y)
    (hl : 1 < |x*y|) (hs : |x*y| < t^2)
    {k : ℕ} (hk : 0 < k) (j : ℤ) : x^k*e^j ≠ y^k*f^j := by
  have hn := abs_pos.mp (lt_trans (by norm_num) hl)
  have he0 : e ≠ 0 := left_ne_zero_of_mul (hu ▸ (by norm_num : (-1:ℝ) ≠ 0))
  have hf0 : f ≠ 0 := right_ne_zero_of_mul (hu ▸ (by norm_num : (-1:ℝ) ≠ 0))
  have hy : y ≠ 0 := right_ne_zero_of_mul hn
  intro hc
  obtain ⟨i,hi⟩ := ratio_power he ht hu h.pair (left_ne_zero_of_mul hn) hy hg hk hc
  have ha : |x| = |e^i|^2 * |y| := by
    apply (div_eq_iff (abs_ne_zero.mpr hy)).mp
    rw [← abs_div]
    rcases hi with h1|h1 <;> rw [h1, mul_comm 2 i, zpow_mul] <;>
      simp only [abs_neg, zpow_ofNat, abs_pow]
  have hb : |x*e^(-i)| = |y*f^(-i)| := by
    rw [abs_mul, abs_mul, ha, zpow_neg, abs_inv, zpow_neg, abs_inv,
      ← inv_eq_of_mul_eq_one_right (abs_zpow_mul hu i), inv_inv]
    have hp : |e^i| ≠ 0 := abs_ne_zero.mpr (zpow_ne_zero i he0)
    field_simp
  have hd : |x*e^(-i)*(y*f^(-i))| = |x*y| := by
    rw [mul_mul_mul_comm,abs_mul, abs_mul (e^(-i)), abs_zpow_mul hu, mul_one]
  obtain ⟨d,h1,h2⟩ := (h.pair.mul ht (he.zpow ht hu (-i))).small ht0
    (hd.trans_lt hs) (abs_eq_abs.mp hb)
  have hx' : x = d*e^i := by rw [← h1, zpow_neg, mul_assoc, inv_mul_cancel₀
    (zpow_ne_zero _ he0), mul_one]
  have hy' : y = d*f^i := by rw [← h2, zpow_neg, mul_assoc, inv_mul_cancel₀
    (zpow_ne_zero _ hf0), mul_one]
  have ha' := h.scalar ht0 (he.zpow ht hu i) hx' hy'
  rw [← hd,h1,h2,abs_mul,ha',mul_one] at hl
  exact lt_irrefl _ hl

end QuadraticReturn

#print axioms QuadraticReturn.no_return
