import BrightCoefficients

/-!
# Polynomial witnesses on the unit interval
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

structure PC where
  xs : List ℤ
  d : ℕ
  hd : 0 < d

namespace PC

def val (p : PC) (t : ℝ) : ℝ := Coefs.eval p.xs t / p.d

def poly (p : PC) : Polynomial ℝ :=
  Coefs.poly p.xs * Polynomial.C (p.d : ℝ)⁻¹

def add (p q : PC) : PC :=
  ⟨Coefs.add (Coefs.scale q.d p.xs) (Coefs.scale p.d q.xs), p.d * q.d, Nat.mul_pos p.hd q.hd⟩

def sub (p q : PC) : PC :=
  ⟨Coefs.add (Coefs.scale q.d p.xs) (Coefs.scale (-(p.d : ℤ)) q.xs),
    p.d * q.d, Nat.mul_pos p.hd q.hd⟩

def mul (p q : PC) : PC :=
  ⟨Coefs.mul p.xs q.xs, p.d * q.d, Nat.mul_pos p.hd q.hd⟩

def frac (x : Fr) : PC := ⟨[x.n], x.d, x.hd⟩

def diff (p : PC) : PC := ⟨Coefs.diff p.xs, p.d, p.hd⟩

def avg (p : PC) : Fr := (Coefs.avg p.xs 0).mul ⟨1,p.d,p.hd⟩

def atOne (p : PC) : Fr := ⟨Coefs.atOne p.xs,p.d,p.hd⟩

lemma dpos (p : PC) : 0 < (p.d : ℝ) := by exact_mod_cast p.hd

lemma continuous (p : PC) : Continuous p.val :=
  (Coefs.continuous _).div_const _

lemma deriv (p : PC) (t : ℝ) :
    HasDerivAt p.val (p.diff.val t) t := (Coefs.deriv p.xs t).div_const _

lemma poly_eval (p : PC) (t : ℝ) : p.poly.eval t = p.val t := by
  simp [poly, val, Coefs.poly_eval, div_eq_mul_inv]

lemma degree (p : PC) : p.poly.natDegree ≤ p.xs.length - 1 := by
  unfold poly
  exact Polynomial.natDegree_mul_le.trans
    (by simpa only [Polynomial.natDegree_C, add_zero] using! Coefs.degree p.xs)

lemma val_frac (x : Fr) (t : ℝ) : (frac x).val t = x.val := by
  simp [frac, val, Coefs.eval, Fr.val]

lemma val_one (p : PC) : p.val 1 = p.atOne.val := by
  simp [val, atOne, Fr.val, Coefs.eval_one]

lemma val_add (p q : PC) (t : ℝ) : (p.add q).val t = p.val t + q.val t := by
  simp only [add, val, Coefs.eval_add, Coefs.eval_scale, Int.cast_natCast, Nat.cast_mul]
  have := p.dpos
  have := q.dpos
  field_simp

lemma val_sub (p q : PC) (t : ℝ) : (p.sub q).val t = p.val t - q.val t := by
  simp only [sub, val, Coefs.eval_add, Coefs.eval_scale, Int.cast_neg,
    Int.cast_natCast, Nat.cast_mul]
  have := p.dpos
  have := q.dpos
  field_simp
  ring

lemma val_mul (p q : PC) (t : ℝ) : (p.mul q).val t = p.val t * q.val t := by
  simp only [mul, val, Coefs.eval_mul, Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

lemma integral (p : PC) : (∫ t in (0 : ℝ)..1, p.val t) = p.avg.val := by
  unfold val
  rw [intervalIntegral.integral_div, avg, Fr.val_mul]
  have h := Coefs.integral p.xs 0
  simp only [pow_zero, one_mul] at h
  rw [h]
  simp [Fr.val, div_eq_mul_inv]

end PC

end BrightABC.Quantile
