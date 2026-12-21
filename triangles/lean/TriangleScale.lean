import PrescribedABC
import CubicClasses

/-!
# Equation (9) and the failure of every logarithmic correction

The quantity in the paper is R² sf(F). Its lower bound with exponent
10 - η is equivalent to integer abc. The same holds for any fixed
cutoff and power in the square-classes paper. Even on this restricted
family, every fixed logarithmic relaxation of exponent 10 fails.
-/

namespace TriangleArticle.Scale

open TriangleKernel (F)
open FreshFactor (sf)
open Prescribed (Restricted)

noncomputable section

variable {x y z M k : ℕ}

def weight (x y z : ℕ) : ℝ :=
  ((R x y z ^ 2 * sf (F (x^2) (y^2)) : ℕ) : ℝ)

def Condition (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ x y z, P x y z →
    A * (x:ℝ)^(10-η) ≤ weight x y z

theorem range (f : Family x y z) :
    0 < x ∧ x ≤ H x y ∧ H x y ≤ 3*x^4 ∧ H x y ≤ x^5 := by
  have hx : 3 ≤ x := by
    have := Nat.le_of_dvd f.hy f.three
    have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp f.lt
    omega
  have hlo : x ≤ H x y := by
    have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) x
    exact h₁.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < x^2+2*y^2))
  have hhi : H x y ≤ 3*x^4 := by
    have := f.lt
    calc
      _ ≤ x^2*(3*x^2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact ⟨f.pos,hlo,hhi,hhi.trans ((Nat.mul_le_mul_right _ hx).trans_eq (pow_succ' x 4).symm)⟩

/-- Two pointwise inequalities. No asymptotic estimate enters here. -/
theorem squeeze (f : Family x y z) :
    (x:ℝ)^10 * lower x y z ^ 2 ≤ 18 * (H x y:ℝ)^4 * weight x y z ∧
    (H x y:ℝ)^4 * weight x y z ≤ 9 * (x:ℝ)^10 * upper x y z ^ 2 := by
  have he : x^2 - y^2 = z^2 := by rw [← f.eq,Nat.add_sub_cancel_left]
  have h₁ := TriangleKernel.triangle_square_bound (pow_pos f.hy 2) f.lt rfl rfl he
  rw [f.sum] at h₁
  have h₂ : H x y ^ 2 ≤ x^2 * F (x^2) (y^2) := by
    unfold F H
    calc
      _ = x^2 * ((x^2*(x^2+2*y^2))*(x^2+2*y^2)) := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        nlinarith [sq_nonneg (x*y)]
  have hs : sf (F (x^2) (y^2)) ≤ F (x^2) (y^2) := by
    have := f.pos
    exact Nat.le_of_dvd (by unfold F; positivity) (FourMarks.sf_dvd _)
  have hlo : x^16 ≤ H x y ^ 4 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left f.size.1 2
  have hhi : H x y ^ 2 ≤ 9*x^8 := by
    calc
      _ ≤ (3*x^4)^2 := Nat.pow_le_pow_left (range f).2.2.1 _
      _ = _ := by ring
  unfold weight lower upper
  norm_cast
  constructor
  · calc
      _ ≤ x^10 * (R x y z ^ 2 * F (x^2) (y^2) * sf (F (x^2) (y^2))) :=
        Nat.mul_le_mul_left _ h₁
      _ ≤ x^10 * (R x y z ^ 2 * (18*x^6) * sf (F (x^2) (y^2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f.size.2))
      _ = 18 * x^16 * (R x y z ^ 2 * sf (F (x^2) (y^2))) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
  · calc
      _ = (H x y ^ 2 * H x y ^ 2) * (R x y z ^ 2 * sf (F (x^2) (y^2))) := by ring
      _ ≤ (9*x^8 * (x^2 * F (x^2) (y^2))) * (R x y z ^ 2 * F (x^2) (y^2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hhi h₂) (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring

private theorem split_four (h : ℝ) (hh : 0 < h) (e : ℝ) :
    (h^(2-e))^2 * h^(2*e) = h^4 := by
  rw [← Real.rpow_mul_natCast hh.le,← Real.rpow_add hh,
    show (2-e)*(2:ℕ)+2*e=(4:ℕ) by push_cast; ring,Real.rpow_natCast]

private theorem split_ten (a : ℝ) (ha : 0 < a) (e : ℝ) :
    a^(10-e) * a^e = a^10 := by
  rw [← Real.rpow_add ha,show 10-e+e=(10:ℕ) by push_cast; ring,Real.rpow_natCast]

theorem of_abc (abc : Iut.ClassicalABC) : Condition Family := by
  intro η hη
  let δ := η/10
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A,hA,h⟩ := EisensteinPower.uniform_of_abc abc δ hd
  refine ⟨A^2/18,by positivity,fun x y z f => ?_⟩
  have hy := f.hy
  have hl := f.lt
  have hs : 0 < Triangle.S (x^2) (y^2) := by unfold Triangle.S; positivity
  have ht : 0 < Triangle.T (x^2) (y^2) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hl) (by positivity)
  have th := h 2 le_rfl _ _ _ hs ht f.primitive (Triangle.identities _ _ hl.le).1
  unfold TriangleForward.G at th
  rw [f.sum] at th
  norm_num at th
  change A * (H x y:ℝ)^(2-δ) ≤ lower x y z at th
  obtain ⟨hp,hxH,_,hH⟩ := range f
  have hx : (0:ℝ) < x := by exact_mod_cast hp
  have hw : (0:ℝ) < H x y := by exact_mod_cast hp.trans_le hxH
  have hδ : (H x y:ℝ)^(2*δ) ≤ (x:ℝ)^η := calc
    _ ≤ ((x:ℝ)^5)^(2*δ) := Real.rpow_le_rpow hw.le (by exact_mod_cast hH) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hx.le,show (5:ℕ)*(2*δ)=η by dsimp [δ]; ring]
  have hw' : A^2 * (H x y:ℝ)^4 ≤ lower x y z ^ 2 * (x:ℝ)^η := by
    rw [← split_four _ hw δ,← mul_assoc,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) th _) hδ (by positivity) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 18*(H x y:ℝ)^4*(x:ℝ)^η by positivity)
  calc
    _ = (x:ℝ)^10 * (A^2 * (H x y:ℝ)^4) := by rw [← split_ten _ hx η]; ring
    _ ≤ (x:ℝ)^10 * (lower x y z ^ 2 * (x:ℝ)^η) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = ((x:ℝ)^10 * lower x y z ^ 2) * (x:ℝ)^η := (mul_assoc ..).symm
    _ ≤ (18 * (H x y:ℝ)^4 * weight x y z) * (x:ℝ)^η :=
      mul_le_mul_of_nonneg_right (squeeze f).1 (by positivity)
    _ = _ := by ring

theorem to_abc (M : ℕ) (hk : 0 < k) (test : Condition (Restricted M k)) :
    Iut.ClassicalABC := by
  apply (Prescribed.cubic_iff M hk).mpr
  intro η hη
  obtain ⟨A,hA,h⟩ := test (2*η) (by positivity)
  refine ⟨Real.sqrt A/3,by positivity,fun x y z g => ?_⟩
  obtain ⟨hp,hxH,_⟩ := range g.fam
  have hx : (0:ℝ) < x := by exact_mod_cast hp
  have hw : (0:ℝ) < H x y := by exact_mod_cast hp.trans_le hxH
  have hu : 0 ≤ upper x y z := by unfold upper; positivity
  have hη' : (x:ℝ)^(2*η) ≤ (H x y:ℝ)^(2*η) :=
    Real.rpow_le_rpow hx.le (by exact_mod_cast hxH) (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) hu (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show 0 < 9*(x:ℝ)^10 by positivity)
  calc
    _ = ((H x y:ℝ)^(2-η))^2 * (A * (x:ℝ)^(10-2*η) * (x:ℝ)^(2*η)) := by
      rw [mul_pow,div_pow,Real.sq_sqrt hA.le,← split_ten _ hx (2*η)]; ring
    _ ≤ ((H x y:ℝ)^(2-η))^2 * (weight x y z * (H x y:ℝ)^(2*η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (h x y z g) hη' (by positivity)
        (by unfold weight; positivity)) (by positivity)
    _ = (H x y:ℝ)^4 * weight x y z := by rw [← split_four _ hw η]; ring
    _ ≤ _ := (squeeze g.fam).2.trans_eq (mul_comm ..)

/-- Equation (9) in the main paper. -/
theorem classicalABC_iff : Iut.ClassicalABC ↔ Condition Family := by
  refine ⟨of_abc,fun h => to_abc 1 (by decide : 0 < 1) ?_⟩
  intro η he
  obtain ⟨A,hA,h⟩ := h η he
  exact ⟨A,hA,fun x y z g => h x y z g.fam⟩

theorem restricted_iff (M : ℕ) (hk : 0 < k) :
    Iut.ClassicalABC ↔ Condition (Restricted M k) := by
  refine ⟨fun abc η he => ?_,to_abc M hk⟩
  obtain ⟨A,hA,h⟩ := of_abc abc η he
  exact ⟨A,hA,fun x y z g => h x y z g.fam⟩

/-- For arbitrarily large x, weight times B(log x)^α is strictly below x^10.
The cutoff M and the power k can be prescribed in advance. -/
theorem logarithmic_endpoint (M : ℕ) (hk : 0 < k)
    (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ x y z, Restricted M k x y z ∧ N < x ∧
      B * Real.log (x:ℝ)^α * weight x y z < (x:ℝ)^10 := by
  obtain ⟨x,y,z,g,hn,h⟩ :=
    Prescribed.logarithmic_endpoint M hk (α/2) (3*Real.sqrt B)
      (by positivity) (by positivity) (N^5)
  obtain ⟨hp,hxH,_,hhi⟩ := range g.fam
  have hn' : N < x := by
    by_contra! hle
    exact hn.not_ge (hhi.trans (Nat.pow_le_pow_left hle 5))
  refine ⟨x,y,z,g,hn',?_⟩
  have hx : (0:ℝ) < x := by exact_mod_cast hp
  have hw : (0:ℝ) < H x y := by exact_mod_cast hp.trans_le hxH
  have hl : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have he : Real.log (x:ℝ) ≤ Real.log (H x y:ℝ) :=
    Real.log_le_log hx (by exact_mod_cast hxH)
  have hg := hl.trans he
  have hu : 0 ≤ upper x y z := by unfold upper; positivity
  have hc : (Real.log (H x y:ℝ)^(α/2))^2 = Real.log (H x y:ℝ)^α := by
    rw [← Real.rpow_mul_natCast hg,show α/2*(2:ℕ)=α by push_cast; ring]
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ (H x y:ℝ)^4 by positivity)
  calc
    _ = (B * Real.log (x:ℝ)^α) * ((H x y:ℝ)^4 * weight x y z) := by ring
    _ ≤ (B * Real.log (H x y:ℝ)^α) * (9*(x:ℝ)^10 * upper x y z ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl he hα) hB.le)
        (squeeze g.fam).2 (by unfold weight; positivity) (by positivity)
    _ = (x:ℝ)^10 * (3*Real.sqrt B * Real.log (H x y:ℝ)^(α/2) * upper x y z)^2 := by
      rw [mul_pow (_ * _ * _) (upper x y z),mul_pow (_ * _) (_ ^ (_ / _)),
        hc,mul_pow,Real.sq_sqrt hB.le]
      ring
    _ < (x:ℝ)^10 * ((H x y:ℝ)^2)^2 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by positivity) (by decide)) (by positivity)
    _ = _ := by ring

end
end TriangleArticle.Scale

#print axioms TriangleArticle.Scale.classicalABC_iff
#print axioms TriangleArticle.Scale.restricted_iff
#print axioms TriangleArticle.Scale.logarithmic_endpoint
