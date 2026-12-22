import PrescribedTransfer
import PowerEquivalence
import TriangleLog

/-!
# Equivalence with abc under an effective congruence and a power condition

The comparison uses D = rad(STH), D = R F, or any intermediate
denominator. All logarithmic endpoint bounds fail on the same family.
-/

namespace TriangleArticle.Prescribed

open TriangleKernel (F)
open UniqueFactorizationMonoid
noncomputable section

variable {X Y Z x y z k M : ℕ}

def factor (M k : ℕ) := 2*loss M k
def exponent (M k : ℕ) := 2*degree M k+1

theorem factor_pos (M : ℕ) (hk : 0 < k) : 0 < factor M k := by
  have := period_pos M
  unfold factor loss
  positivity

theorem exponent_pos (M k : ℕ) : 0 < exponent M k := Nat.succ_pos _

private theorem height_range (f : Family X Y Z) :
    3 ≤ X ∧ X^4 ≤ H X Y ∧ H X Y ≤ 3*X^4 := by
  have hy : 3 ≤ Y := Nat.le_of_dvd f.hy f.three
  have hl := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp f.lt
  have := f.lt
  refine ⟨by omega,?_,?_⟩
  · unfold H; nlinarith
  · calc
      _ ≤ X^2*(3*X^2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

/-- The comparison for the prescribed subfamily, starting from the original sum.
The constant is 64 L k, with L = period M. -/
theorem from_sum (M : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (cop : a.Coprime b) (e : a+b=c) (hk : 0 < k) :
    ∃ x y z, Restricted M k x y z ∧
      c * (R x y z * F (x^2) (y^2)) <
        64 * period M * k * (H x y)^2 * radical (a*b*c) ∧
      c^8 ≤ H x y ∧
      H x y ≤ 3 * (2 * 4^(2*period M))^(8*k) * c^(32*period M*k) := by
  obtain ⟨X,Y,Z,f,hr,_,_,_,hl,hu⟩ := TriangleArticle.reverse ha hb cop e
  obtain ⟨x,y,z,h,hs,hX,_,hx⟩ := transfer M f hk
  obtain ⟨_,h₁,h₂⟩ := height_range h.fam
  have hp := h.fam.pos
  have hr₀ : 0 < R X Y Z := Nat.radical_pos _
  have hr₁ : 0 < R x y z := Nat.radical_pos _
  have hr₂ : 0 < radical (a*b*c) := Nat.radical_pos _
  have hF : 0 < F (x^2) (y^2) := by unfold F; positivity
  refine ⟨x,y,z,h,?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := R X Y Z)
    calc
      _ = (c * R X Y Z) * (R x y z * F (x^2) (y^2)) := by ring
      _ < 2 * X^2 * radical (a*b*c) * (R x y z * F (x^2) (y^2)) :=
        Nat.mul_lt_mul_of_pos_right hr (by positivity)
      _ = (X^2 * R x y z) * (2 * radical (a*b*c) * F (x^2) (y^2)) := by ring
      _ ≤ (loss M k * x^2 * R X Y Z) * (2 * radical (a*b*c) * F (x^2) (y^2)) :=
        Nat.mul_le_mul_right _ hs
      _ = (x^2 * F (x^2) (y^2)) * (2 * loss M k * R X Y Z * radical (a*b*c)) := by ring
      _ ≤ (2 * (H x y)^2) * (2 * loss M k * R X Y Z * radical (a*b*c)) :=
        Nat.mul_le_mul_right _ h.fam.cubic.le
      _ = _ := by unfold loss; ring
  · calc
      c^8 = (c^2)^4 := by ring
      _ ≤ x^4 := Nat.pow_le_pow_left (hl.trans hX) _
      _ ≤ _ := h₁
  · have hm : 2*X ≤ 4*c^2 := by omega
    have hu' : x ≤ (2*(4*c^2)^(2*period M))^(2*k) :=
      hx.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm _)) _)
    calc
      _ ≤ 3*x^4 := h₂
      _ ≤ 3*((2*(4*c^2)^(2*period M))^(2*k))^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' _)
      _ = _ := by
        rw [← pow_mul, mul_pow 4, ← mul_assoc (2:ℕ), mul_pow (2 * 4^_), ← pow_mul, ← pow_mul]
        ring

private theorem positive (f : Family X Y Z) : (0:ℝ) < H X Y ∧ 0 < upper X Y Z := by
  have hx := f.pos
  have hr : 0 < R X Y Z := Nat.radical_pos _
  unfold H upper F
  constructor <;> positivity

private theorem height_le (f : Family X Y Z) : (H X Y:ℝ) ≤ upper X Y Z := by
  have hr : 1 ≤ R X Y Z := Nat.radical_pos _
  have hx := f.pos
  have hx1 : 1 ≤ 2*X^2+Y^2 := by have := pow_pos hx 2; omega
  unfold upper
  norm_cast
  calc
    _ ≤ (X^2+Y^2)*(2*X^2+Y^2)*(X^2+2*Y^2) := by
      unfold H
      exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hx1))
    _ ≤ _ := Nat.le_mul_of_pos_left _ hr

/-- A comparison directly in the variables and denominator of the article. -/
theorem comparison (M : ℕ) (f : Family X Y Z) (hk : 0 < k) :
    ∃ x y z, Restricted M k x y z ∧ H X Y ≤ 3*H x y ∧
      H x y ≤ H X Y ^ exponent M k ∧
      (H X Y:ℝ)^2 * upper x y z ≤ factor M k * (H x y:ℝ)^2 * upper X Y Z := by
  obtain ⟨x,y,z,h,hr,hlo,hhi,_⟩ := transfer M f hk
  obtain ⟨hx,hh₁,hh₂⟩ := height_range f
  obtain ⟨_,hs₁,hs₂⟩ := height_range h.fam
  have hu : H X Y ^ 2 ≤ X^2 * F (X^2) (Y^2) := by
    unfold F H
    calc
      _ = X^2 * ((X^2*(X^2+2*Y^2))*(X^2+2*Y^2)) := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        nlinarith [sq_nonneg (X*Y)]
  have he : x^2 * F (x^2) (y^2) ≤ 2*H x y ^ 2 := h.fam.cubic.le
  refine ⟨x,y,z,h,?_,?_,?_⟩
  · exact hh₂.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hlo _).trans hs₁))
  · have h3 : 3 ≤ H X Y := hx.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hh₁)
    calc
      _ ≤ 3*x^4 := hs₂
      _ ≤ 3*((X^2)^(degree M k))^4 := by
        have hsq : 2*X ≤ X^2 := by nlinarith
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hhi.trans (Nat.pow_le_pow_left hsq _)) _)
      _ = 3*(X^4)^(2*degree M k) := by ring
      _ ≤ H X Y * (H X Y)^(2*degree M k) := Nat.mul_le_mul h3 (Nat.pow_le_pow_left hh₁ _)
      _ = _ := by unfold exponent; rw [pow_succ']
  · unfold upper
    norm_cast
    calc
      _ ≤ X^2 * F (X^2) (Y^2) * (R x y z * F (x^2) (y^2)) := Nat.mul_le_mul_right _ hu
      _ = (X^2 * R x y z)*(F (X^2) (Y^2)*F (x^2) (y^2)) := by ring
      _ ≤ (loss M k*x^2*R X Y Z)*(F (X^2) (Y^2)*F (x^2) (y^2)) :=
        Nat.mul_le_mul_right _ hr
      _ = loss M k*(R X Y Z*F (X^2) (Y^2))*(x^2*F (x^2) (y^2)) := by ring
      _ ≤ loss M k*(R X Y Z*F (X^2) (Y^2))*(2*H x y^2) := Nat.mul_le_mul_left _ he
      _ = _ := by unfold factor; ring

def Test (M k : ℕ) (D : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ x y z, Restricted M k x y z →
    A * (H x y:ℝ)^(2-ε) ≤ D x y z

private theorem forward (M k : ℕ) (D : ℕ → ℕ → ℕ → ℝ)
    (lo : ∀ x y z, Restricted M k x y z → lower x y z ≤ D x y z)
    (abc : Iut.ClassicalABC) : Test M k D := by
  intro ε he
  obtain ⟨A,hA,h⟩ := EisensteinPower.uniform_of_abc abc ε he
  refine ⟨A,hA,fun x y z g => ?_⟩
  have f := g.fam
  have hy := f.hy
  have hl := f.lt
  have hs : 0 < Triangle.S (x^2) (y^2) := by unfold Triangle.S; positivity
  have ht : 0 < Triangle.T (x^2) (y^2) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hl) (by positivity)
  have th := h 2 (by decide) _ _ _ hs ht f.primitive (Triangle.identities _ _ hl.le).1
  unfold TriangleForward.G at th
  rw [f.sum] at th
  norm_num at th
  exact th.trans (lo x y z g)

private theorem backward (M : ℕ) (hk : 0 < k) (D : ℕ → ℕ → ℕ → ℝ)
    (hi : ∀ x y z, Restricted M k x y z → D x y z ≤ upper x y z)
    (test : Test M k D) : Iut.ClassicalABC := by
  apply full_cubic_iff.mpr
  intro ε he
  have ht : (0:ℝ) < exponent M k := by exact_mod_cast exponent_pos M k
  have hf : (0:ℝ) < factor M k := by exact_mod_cast factor_pos M hk
  let δ := ε / (exponent M k:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,h⟩ := test δ hd
  refine ⟨factor M k / A,by positivity,fun X Y Z f => ?_⟩
  obtain ⟨x,y,z,g,_,hu,hs⟩ := comparison M f hk
  have hx := (positive g.fam).1
  obtain ⟨hX,hU⟩ := positive f
  have hm : (H x y:ℝ)^δ ≤ (upper X Y Z)^ε := by
    calc
      _ ≤ ((H X Y:ℝ)^exponent M k)^δ :=
        Real.rpow_le_rpow hx.le (by exact_mod_cast hu) hd.le
      _ = (H X Y:ℝ)^ε := by
        rw [← Real.rpow_natCast_mul hX.le,show (exponent M k:ℝ)*δ=ε by
          unfold δ; field_simp]
      _ ≤ _ := Real.rpow_le_rpow hX.le (height_le f) he.le
  have ht' : A*(H x y:ℝ)^(2-δ) ≤ upper x y z := (h x y z g).trans (hi x y z g)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < A*(H x y:ℝ)^(2-δ) by positivity)
  calc
    _ ≤ (H X Y:ℝ)^2 * upper x y z := mul_le_mul_of_nonneg_left ht' (by positivity)
    _ ≤ _ := hs
    _ = (factor M k:ℝ) * ((H x y:ℝ)^(2-δ)*(H x y:ℝ)^δ) * upper X Y Z := by
      rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_two]
    _ ≤ (factor M k:ℝ) * ((H x y:ℝ)^(2-δ)*upper X Y Z^ε) * upper X Y Z := by gcongr
    _ = _ := by rw [Real.rpow_add hU,Real.rpow_one]; field_simp

theorem classicalABC_iff (M : ℕ) (hk : 0 < k) (D : ℕ → ℕ → ℕ → ℝ)
    (lo : ∀ x y z, Restricted M k x y z → lower x y z ≤ D x y z)
    (hi : ∀ x y z, Restricted M k x y z → D x y z ≤ upper x y z) :
    Iut.ClassicalABC ↔ Test M k D := ⟨forward M k D lo,backward M hk D hi⟩

theorem radical_iff (M : ℕ) (hk : 0 < k) : Iut.ClassicalABC ↔ Test M k lower :=
  classicalABC_iff M hk _ (fun _ _ _ _ => le_rfl) (fun _ _ _ g => g.fam.lower_le_upper)

theorem cubic_iff (M : ℕ) (hk : 0 < k) : Iut.ClassicalABC ↔ Test M k upper :=
  classicalABC_iff M hk _ (fun _ _ _ g => g.fam.lower_le_upper) (fun _ _ _ _ => le_rfl)

/-- Even on this restricted family a fixed logarithmic correction fails. -/
theorem logarithmic_endpoint (M : ℕ) (hk : 0 < k)
    (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ x y z, Restricted M k x y z ∧ N < H x y ∧
      B * Real.log (H x y : ℝ)^α * upper x y z < (H x y : ℝ)^2 := by
  have ht : (0:ℝ) < exponent M k := by exact_mod_cast exponent_pos M k
  have hf : (0:ℝ) < factor M k := by exact_mod_cast factor_pos M hk
  let C := (factor M k:ℝ)*B*(exponent M k:ℝ)^α
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨X,Y,Z,f,hN,hr⟩ := Endpoint.all_log_powers α C hα hc (3*N)
  obtain ⟨x,y,z,h,hl,hu,hs⟩ := comparison M f hk
  obtain ⟨hx,hp⟩ := positive h.fam
  have hX : (1:ℝ) ≤ H X Y := by exact_mod_cast (show 1 ≤ H X Y by omega)
  have he : N < H x y := by omega
  have hg : Real.log (H x y:ℝ)^α ≤ (exponent M k:ℝ)^α * Real.log (H X Y:ℝ)^α := by
    have hh := Real.log_le_log hx (show (H x y:ℝ) ≤ (H X Y:ℝ)^exponent M k by exact_mod_cast hu)
    rw [Real.log_pow] at hh
    have hh' := Real.rpow_le_rpow
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ H x y by omega))) hh hα
    rwa [Real.mul_rpow ht.le (Real.log_nonneg hX)] at hh'
  refine ⟨x,y,z,h,he,?_⟩
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (H X Y:ℝ))
  have hr' : C*Real.log (H X Y:ℝ)^α*upper X Y Z < (H X Y:ℝ)^2 := hr
  calc
    _ ≤ (H X Y:ℝ)^2 *
        (B*((exponent M k:ℝ)^α*Real.log (H X Y:ℝ)^α)*upper x y z) := by gcongr
    _ = (B*(exponent M k:ℝ)^α * Real.log (H X Y:ℝ)^α) *
        ((H X Y:ℝ)^2 * upper x y z) := by ring
    _ ≤ (B*(exponent M k:ℝ)^α * Real.log (H X Y:ℝ)^α) *
        (factor M k * (H x y:ℝ)^2 * upper X Y Z) :=
      mul_le_mul_of_nonneg_left hs (by have := Real.log_nonneg hX; positivity)
    _ = (C*Real.log (H X Y:ℝ)^α*upper X Y Z)*(H x y:ℝ)^2 := by unfold C; ring
    _ < _ := mul_lt_mul_of_pos_right hr' (by positivity)

end
end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.from_sum
#print axioms TriangleArticle.Prescribed.comparison
#print axioms TriangleArticle.Prescribed.classicalABC_iff
#print axioms TriangleArticle.Prescribed.radical_iff
#print axioms TriangleArticle.Prescribed.cubic_iff
#print axioms TriangleArticle.Prescribed.logarithmic_endpoint
