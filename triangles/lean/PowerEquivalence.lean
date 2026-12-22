import PowerTransfer

/-!
# Integer abc on all perfect powers of the Eisenstein norm

Lower n ε A gives the radical bound with exponent 3 - 2/n - ε.
The same A works for every n ≥ 1 in the forward direction. A single
fixed n suffices in the converse. The hypotheses here are positive
integers with a coprime pair and an actual n-th power, not a 2n-th power.
-/

namespace EisensteinPower

open TriangleForward (Q G)
open UniqueFactorizationMonoid

def Loss : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
      (c:ℝ) ≤ K * (radical (a*b*c):ℕ) * (c:ℝ)^ε

theorem abc_iff_loss : Iut.ClassicalABC ↔ Loss := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC⟩ := h ε hε
    let K := max 1 C
    have hk : 1 ≤ K := le_max_left _ _
    have hp : 0 < K := lt_of_lt_of_le zero_lt_one hk
    refine ⟨K,hp,fun a b c ha hb cop e => ?_⟩
    let r : ℝ := (radical (a*b*c):ℕ)
    have hr : 0 < r := by unfold r; exact_mod_cast Nat.radical_pos _
    have hc : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    rcases le_total r (c:ℝ) with hrc|hcr
    · calc
        _ ≤ C * r^(1+ε) := hC a b c ha hb cop e
        _ ≤ K * r^(1+ε) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = K * r * r^ε := by rw [Real.rpow_add hr,Real.rpow_one,mul_assoc]
        _ ≤ K * r * (c:ℝ)^ε := by gcongr
    · calc
        _ ≤ r := hcr
        _ ≤ K * r := le_mul_of_one_le_left hr.le hk
        _ ≤ K * r * (c:ℝ)^ε :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hc hε.le)
  · intro h ε hε
    have ht : 0 < 1+ε := by positivity
    obtain ⟨K,hK,hs⟩ := h (ε/(1+ε)) (by positivity)
    refine ⟨K^(1+ε),fun a b c ha hb cop e => ?_⟩
    have hc : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have he := Real.rpow_le_rpow hc.le (hs a b c ha hb cop e) ht.le
    rw [Real.rpow_add hc,Real.rpow_one,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hc.le,
      div_mul_cancel₀ _ ht.ne'] at he
    exact le_of_mul_le_mul_right he (Real.rpow_pos_of_pos hc _)

/-- The target in multiplicative form, with no division by k. -/
def Bound (n : ℕ) (ε K : ℝ) : Prop :=
  ∀ x y k : ℕ, 0 < x → 0 < y → x.Coprime y → Q x y = k^n →
    ((x+y:ℕ):ℝ)^3 ≤ K*k*(radical (G x y):ℕ)*((x+y:ℕ):ℝ)^ε

def Lower (n : ℕ) (ε A : ℝ) : Prop :=
  ∀ x y k : ℕ, 0 < x → 0 < y → x.Coprime y → Q x y = k^n →
    A * ((x+y:ℕ):ℝ)^(3-2/(n:ℝ)-ε) ≤ (radical (G x y):ℕ)

def Estimate (n : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ Lower n ε A

def UniformEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → Lower n ε A

variable {x y k n : ℕ} {ε A K : ℝ}

theorem root_range (hn : 0 < n) (eq : Q x y = k^n) :
    (k:ℝ) ≤ ((x+y:ℕ):ℝ)^(2/(n:ℝ)) ∧ ((x+y:ℕ):ℝ)^(2/(n:ℝ)) ≤ 2*k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw : (((x+y:ℕ):ℝ)^(2/(n:ℝ)))^n = ((x+y:ℕ):ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ hn'.ne',Real.rpow_two]
  obtain ⟨hl,hu⟩ := basic x y
  rw [eq] at hl hu
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
    rw [hw]
    exact_mod_cast hu
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
    rw [hw,mul_pow]
    have h2 : 2 ≤ 2^n := Nat.le_self_pow hn.ne' _
    have h : (x+y)^2 ≤ 2^n*k^n :=
      (show (x+y)^2 ≤ 2*k^n by omega).trans (Nat.mul_le_mul_right _ h2)
    exact_mod_cast h

private theorem scale_rpow (w : ℝ) (hw : 0 < w) (n : ℕ) (ε : ℝ) :
    w^(3-2/(n:ℝ)-ε) * (w^(2/(n:ℝ)) * w^ε) = w^3 := by
  rw [← Real.rpow_add hw,← Real.rpow_add hw,
    show (3:ℝ)-2/n-ε+(2/n+ε) = (3:ℕ) by push_cast; ring,Real.rpow_natCast]

theorem lower_of_bound (hn : 0 < n) (hp : 0 < K) (h : Bound n ε K) :
    Lower n ε K⁻¹ := by
  intro x y k hx hy cop eq
  let w : ℝ := ((x+y:ℕ):ℝ)
  let r : ℝ := (radical (G x y):ℕ)
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; exact_mod_cast Nat.radical_pos _
  apply le_of_mul_le_mul_right _ (show 0 < w^(2/(n:ℝ))*w^ε by positivity)
  calc
    _ = K⁻¹ * w^3 := by rw [mul_assoc,scale_rpow w hw]
    _ ≤ K⁻¹ * (K * k * r * w^ε) :=
      mul_le_mul_of_nonneg_left (h x y k hx hy cop eq) (by positivity)
    _ = r * ((k:ℝ) * w^ε) := by field_simp
    _ ≤ r * (w^(2/(n:ℝ))*w^ε) := by gcongr; exact (root_range hn eq).1

theorem bound_of_lower (hn : 0 < n) (hp : 0 < A) (h : Lower n ε A) :
    Bound n ε (2/A) := by
  intro x y k hx hy cop eq
  let w : ℝ := ((x+y:ℕ):ℝ)
  let r : ℝ := (radical (G x y):ℕ)
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; exact_mod_cast Nat.radical_pos _
  calc
    _ = w^(3-2/(n:ℝ)-ε) * (w^(2/(n:ℝ)) * w^ε) := (scale_rpow w hw n ε).symm
    _ ≤ (r/A) * (2*k*w^ε) := by
      gcongr
      · exact (le_div_iff₀' hp).mpr (h x y k hx hy cop eq)
      · exact (root_range hn eq).2
    _ = 2/A*k*r*w^ε := by ring

theorem uniform_of_abc (h : Iut.ClassicalABC) : UniformEstimate := by
  intro ε he
  obtain ⟨C,hC,ht⟩ := abc_iff_loss.mp h (ε/6) (by positivity)
  refine ⟨(4*C)⁻¹,by positivity,fun n hn => ?_⟩
  apply lower_of_bound hn (by positivity)
  intro x y k hx hy cop eq
  by_cases h1 : n = 1
  · rw [h1,pow_one] at eq
    let w : ℝ := ((x+y:ℕ):ℝ)
    let D : ℝ := (radical (G x y):ℕ)
    have hw : 1 ≤ w := by unfold w; exact_mod_cast (show 1 ≤ x+y by omega)
    have hD : 0 < D := by unfold D; exact_mod_cast Nat.radical_pos _
    have hl : w ≤ C*D*w^ε :=
      (ht x y (x+y) hx hy cop rfl).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hw (by linarith)) (by positivity))
    have hb : w^2 ≤ 4*(k:ℝ) := by
      unfold w
      exact_mod_cast (show (x+y)^2 ≤ 4*k by rw [← eq]; linarith [(basic x y).1])
    calc
      _ = w^2*w := by unfold w; ring
      _ ≤ (4*k)*(C*D*w^ε) := mul_le_mul hb hl (by linarith) (by positivity)
      _ = _ := by unfold D w; ring
  obtain ⟨r,s,hr,hs,hc,heq,h₁,h₂⟩ := forward (by omega : 2 ≤ n) hx hy cop eq
  let T : ℝ := (((k^n)^3:ℕ):ℝ)
  let R : ℝ := (radical (r*s*(k^n)^3):ℕ)
  let w : ℝ := ((x+y:ℕ):ℝ)
  let D : ℝ := (radical (G x y):ℕ)
  have hR : 0 < R := by unfold R; exact_mod_cast Nat.radical_pos _
  have hD : 0 < D := by unfold D; exact_mod_cast Nat.radical_pos _
  have hT : 0 ≤ T := by unfold T; positivity
  have hw : 0 < w := by unfold w; positivity
  have hp : T^(ε/6) ≤ w^ε := calc
    _ ≤ (w^6)^(ε/6) := Real.rpow_le_rpow hT (by unfold T w; exact_mod_cast h₂) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hw.le]
      congr 1
      push_cast
      ring
  have h' : T ≤ C * R * w^ε :=
    (ht r s _ hr hs hc heq).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  apply le_of_mul_le_mul_right _ hR
  calc
    _ ≤ 4 * T * k * D := by unfold T R D; exact_mod_cast h₁
    _ ≤ 4 * (C * R * w^ε) * k * D := by gcongr
    _ = 4*C*k*D*w^ε * R := by ring

private theorem k_pos (hx : 0 < x) (eq : Q x y = k^n) (hn : 0 < n) : 0 < k := by
  have h : 0 < Q x y := by unfold Q; positivity
  by_contra! h0
  rw [eq,show k = 0 by omega,zero_pow hn.ne'] at h
  omega

theorem abc_of_estimate (hn : 0 < n) (h : Estimate n) : Iut.ClassicalABC := by
  apply abc_iff_loss.mpr
  intro ε he
  let δ := ε / (2*(n:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,hlo⟩ := h δ hd
  let K := 2/A
  have hk : 0 < K := by unfold K; positivity
  refine ⟨2*(n:ℝ)*K*(2:ℝ)^δ,by positivity,fun a b c ha hb hab e => ?_⟩
  obtain ⟨x,y,k,hx,hy,hxy,eq,h₁,h₂⟩ := reverse ha hb hab e hn
  let w : ℝ := ((x+y:ℕ):ℝ)
  let R : ℝ := (radical (G x y):ℕ)
  let D : ℝ := (radical (a*b*c):ℕ)
  have hR : 0 < R := by unfold R; exact_mod_cast Nat.radical_pos _
  have hD : 0 < D := by unfold D; exact_mod_cast Nat.radical_pos _
  have hw : 0 < w := by unfold w; positivity
  have hc : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hp : (0:ℝ) < k := by exact_mod_cast k_pos hx eq hn
  have hδ : ((2*n:ℕ):ℝ)*δ = ε := by
    unfold δ
    push_cast
    field_simp
  have hscale : w^δ ≤ (2:ℝ)^δ * (c:ℝ)^ε := calc
    _ ≤ (2*(c:ℝ)^(2*n))^δ := Real.rpow_le_rpow hw.le (by unfold w; exact_mod_cast h₂) hd.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hc.le,hδ]
  have h' : w^3 ≤ K*k*R*((2:ℝ)^δ * (c:ℝ)^ε) :=
    (bound_of_lower hn hA hlo x y k hx hy hxy eq).trans
      (mul_le_mul_of_nonneg_left hscale (by positivity))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < k*R by positivity)
  calc
    _ ≤ 2*(n:ℝ)*w^3*D := by
      rw [← mul_assoc (c:ℝ)]
      unfold w R D
      exact_mod_cast h₁
    _ ≤ 2*(n:ℝ)*(K*k*R*((2:ℝ)^δ * (c:ℝ)^ε))*D := by gcongr
    _ = 2*(n:ℝ)*K*(2:ℝ)^δ*D*(c:ℝ)^ε * (k*R) := by ring

/-- An equivalence for each fixed exponent. -/
theorem classicalABC_iff (hn : 0 < n) : Iut.ClassicalABC ↔ Estimate n := by
  refine ⟨fun h ε hε => ?_, abc_of_estimate (by omega)⟩
  obtain ⟨A,hA,hlo⟩ := uniform_of_abc h ε hε
  exact ⟨A,hA,hlo n hn⟩

/-- The lower-bound constant is independent of n. -/
theorem classicalABC_iff_uniform : Iut.ClassicalABC ↔ UniformEstimate := by
  refine ⟨uniform_of_abc, fun h => ?_⟩
  apply abc_of_estimate (by decide : 0 < 2)
  intro ε he
  obtain ⟨A,hA,hlo⟩ := h ε he
  exact ⟨A,hA,hlo 2 (by decide)⟩

end EisensteinPower

#print axioms EisensteinPower.abc_iff_loss
#print axioms EisensteinPower.root_range
#print axioms EisensteinPower.uniform_of_abc
#print axioms EisensteinPower.abc_of_estimate
#print axioms EisensteinPower.classicalABC_iff
#print axioms EisensteinPower.classicalABC_iff_uniform
