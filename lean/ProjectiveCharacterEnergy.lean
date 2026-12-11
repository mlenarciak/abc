import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
Energy inequality for the projective character matrix in Note 84.
Both the field and the split quadratic algebra have trace form
2(x₁y₁ - c x₂y₂) in their standard basis. The proof first sums over
the vector space, then groups the nonzero vectors by lines. The two
families of representatives need not be complete or equal.
-/

namespace ProjectiveCharacter

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def traceForm (c : F) (x y : F × F) : F :=
  2 * (x.1 * y.1 - c * x.2 * y.2)

def entry (c : F) (x y : F × F) : ℤ := quadraticChar F (traceForm c x y)

def Separate {ι : Type*} (v : ι → F × F) : Prop :=
  ∀ i j, i ≠ j → (v i).1 * (v j).2 ≠ (v i).2 * (v j).1

omit [DecidableEq F] in
private theorem coordinates {c : F} (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    {x y : F × F} (h : x.1 * y.2 ≠ x.2 * y.1) :
    Function.Bijective (fun z : F × F => (traceForm c z x, traceForm c z y)) := by
  apply Finite.injective_iff_bijective.mp
  intro z w he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [traceForm] at hx hy
  have hdet := sub_ne_zero.mpr h
  apply Prod.ext
  · apply mul_left_cancel₀ (mul_ne_zero h2 hdet)
    linear_combination y.2 * hx - x.2 * hy
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 hc) hdet)
    linear_combination y.1 * hx - x.1 * hy

theorem off_diagonal {c : F} (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    (hF : ringChar F ≠ 2) {x y : F × F} (h : x.1 * y.2 ≠ x.2 * y.1) :
    ∑ z : F × F, entry c z x * entry c z y = 0 := by
  let e := Equiv.ofBijective _ (coordinates hc h2 h)
  calc
    _ = ∑ z : F × F, quadraticChar F z.1 * quadraticChar F z.2 :=
      e.sum_comp (fun z => quadraticChar F z.1 * quadraticChar F z.2)
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, quadraticChar_sum_zero hF, mul_zero, Finset.sum_const_zero]

private theorem character_energy :
    (∑ a : F, quadraticChar F a ^ 2) = (Fintype.card Fˣ : ℤ) := by
  have h (a : F) : quadraticChar F a ^ 2 = 1 - if a = 0 then 1 else 0 := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [if_neg ha, sub_zero, quadraticChar_sq_one ha]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Fintype.card_units, Nat.cast_sub (Fintype.card_pos (α := F))]
  simp

theorem diagonal {c : F} (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    {x y : F × F} (h : x.1 * y.2 ≠ x.2 * y.1) :
    ∑ z : F × F, entry c z x * entry c z x =
      (Fintype.card Fˣ : ℤ) * Fintype.card F := by
  let e := Equiv.ofBijective _ (coordinates hc h2 h)
  calc
    _ = ∑ z : F × F, quadraticChar F z.1 ^ 2 := by
      simp only [sq]
      exact e.sum_comp (fun z => quadraticChar F z.1 * quadraticChar F z.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        character_energy, mul_comm]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def atRow (c : F) (v : ι → F × F) (f : ι → ℤ) (z : F × F) : ℤ :=
  ∑ i, entry c z (v i) * f i

private theorem weighted_square (c : F) (v : ι → F × F) (f : ι → ℤ) (z : F × F) :
    (atRow c v f z) ^ 2 =
      ∑ i, ∑ j, (entry c z (v i) * entry c z (v j)) * (f i * f j) := by
  rw [atRow, sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem vector_energy [Nontrivial ι] {c : F} (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    (hF : ringChar F ≠ 2) {v : ι → F × F} (hv : Separate v) (f : ι → ℤ) :
    (∑ z, (atRow c v f z) ^ 2) =
      (Fintype.card Fˣ : ℤ) * (Fintype.card F * ∑ i, f i ^ 2) := by
  classical
  simp_rw [weighted_square]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · obtain ⟨j, hj⟩ := exists_ne i
    rw [← Finset.sum_mul, diagonal hc h2 (hv i j (Ne.symm hj))]
    ring
  · intro j _ hj
    rw [← Finset.sum_mul, off_diagonal hc h2 hF (hv i j (Ne.symm hj)), zero_mul]
  · simp

private def scales (w : κ → F × F) (y : κ × Fˣ) : F × F :=
  ((y.2 : F) * (w y.1).1, (y.2 : F) * (w y.1).2)

omit [Fintype F] [DecidableEq F] [Fintype κ] in
private theorem scales_injective {w : κ → F × F} (hw : Separate w) (hw0 : ∀ i, w i ≠ 0) :
    Function.Injective (scales w) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only [scales] at hx hy
  have he : i = j := by
    by_contra hne
    apply hw i j hne
    apply mul_left_cancel₀ a.ne_zero
    linear_combination (w j).2 * hx - (w j).1 * hy
  subst j
  have hab : a = b := by
    apply Units.ext
    by_cases h0 : (w i).1 = 0
    · have h1 : (w i).2 ≠ 0 := fun h => hw0 i (Prod.ext h0 h)
      exact mul_right_cancel₀ h1 hy
    · exact mul_right_cancel₀ h0 hx
  rw [hab]

omit [Fintype κ] in
private theorem atRow_scale (c : F) (v : ι → F × F) (f : ι → ℤ)
    (w : κ → F × F) (i : κ) (a : Fˣ) :
    atRow c v f (scales w (i, a)) ^ 2 = atRow c v f (w i) ^ 2 := by
  have hh : atRow c v f (scales w (i, a)) = quadraticChar F (a : F) * atRow c v f (w i) := by
    unfold atRow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have ht : traceForm c (scales w (i, a)) (v j) = (a : F) * traceForm c (w i) (v j) := by
      dsimp [traceForm, scales]
      ring
    rw [entry, entry, ht, map_mul, mul_assoc]
  rw [hh, mul_pow, quadraticChar_sq_one a.ne_zero, one_mul]

/-- Every rectangular submatrix between distinct projective lines has
squared operator norm at most the field size. Here the weights are integral. -/
theorem projective_energy [Nontrivial ι] {c : F} (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    (hF : ringChar F ≠ 2) {v : ι → F × F} (hv : Separate v)
    {w : κ → F × F} (hw : Separate w) (hw0 : ∀ i, w i ≠ 0) (f : ι → ℤ) :
    (∑ i, atRow c v f (w i) ^ 2) ≤ (Fintype.card F : ℤ) * ∑ i, f i ^ 2 := by
  apply (mul_le_mul_iff_right₀ (show (0 : ℤ) < Fintype.card Fˣ by positivity)).mp
  calc
    _ = ∑ y : κ × Fˣ, atRow c v f (scales w y) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [atRow_scale, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ z ∈ Finset.univ.image (scales w), atRow c v f z ^ 2 := by
      rw [Finset.sum_image (scales_injective hw hw0).injOn]
    _ ≤ ∑ z, atRow c v f z ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = _ := vector_energy hc h2 hF hv f

omit [Fintype F] [DecidableEq F] [Fintype ι] in
theorem Separate.nonzero [Nontrivial ι] {v : ι → F × F} (hv : Separate v) (i : ι) :
    v i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  intro hi
  apply hv i j (Ne.symm hj)
  simp [hi]

/-- A common lower bound for the absolute row sums of a rectangular
block. The second version also keeps the trace-zero translates. -/
theorem one_block [Nontrivial ι] [Nontrivial κ] {c : F}
    (hc : c ≠ 0) (h2 : (2 : F) ≠ 0) (hF : ringChar F ≠ 2)
    {v : ι → F × F} (hv : Separate v) {w : κ → F × F} (hw : Separate w)
    (a : ℤ) (h : ∀ i, a ^ 2 ≤ atRow c v (fun _ => 1) (w i) ^ 2) :
    (Fintype.card κ : ℤ) * a ^ 2 ≤ (Fintype.card F : ℤ) * Fintype.card ι := by
  have he := projective_energy hc h2 hF hv hw hw.nonzero (fun _ => 1)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const, one_pow, Finset.card_univ, nsmul_eq_mul, mul_one]
    using hl.trans he

theorem two_blocks [Nontrivial ι] {c : F} (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    (hF : ringChar F ≠ 2) {v : ι → F × F} (hv : Separate v)
    {w : κ ⊕ κ → F × F} (hw : Separate w) (hw0 : ∀ i, w i ≠ 0)
    (J : Finset κ) (a b : ℤ)
    (ha : ∀ i, a ^ 2 ≤ atRow c v (fun _ => 1) (w (.inl i)) ^ 2)
    (hb : ∀ i ∈ J, b ^ 2 ≤ atRow c v (fun _ => 1) (w (.inr i)) ^ 2) :
    (Fintype.card κ : ℤ) * a ^ 2 + J.card * b ^ 2 ≤
      (Fintype.card F : ℤ) * Fintype.card ι := by
  have he := projective_energy hc h2 hF hv hw hw0 (fun _ => 1)
  rw [Fintype.sum_sum_type] at he
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  have h₂ := (Finset.sum_le_sum hb).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
  simpa only [Finset.sum_const, one_pow, Finset.card_univ, nsmul_eq_mul, mul_one]
    using (add_le_add h₁ h₂).trans he

/-- Scalar step of the split calculation with the two coordinate axes. -/
theorem axis_rounding {P q : ℤ} (hP : 0 ≤ P) (hcon : q % 4 = P ^ 2 % 4)
    (he : P ^ 3 + 2 * (P - 1) ^ 2 ≤ q * (P + 2)) : P ^ 2 ≤ q := by
  by_contra! h
  have hd : q ≤ P ^ 2 - 4 := by omega
  have hmul := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ P + 2)
  linarith

private def axisWeights (s : ℤ) : ι ⊕ Bool → ℤ := Sum.elim (fun _ => 1) (fun _ => s)

/-- In the split model, suppose all off-diagonal entries on the
subgroup have one sign, and the diagonal has either sign. Test with
weight 1 on the subgroup and the common sign on both axes. -/
theorem axis_bound [DecidableEq ι] {c : F} (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    (hF : ringChar F ≠ 2) {v : ι ⊕ Bool → F × F} (hv : Separate v)
    (hcon : (Fintype.card F : ℤ) % 4 = (Fintype.card ι : ℤ) ^ 2 % 4)
    {s d : ℤ} (hsign : s = 1 ∨ s = -1) (hdiag : d = 1 ∨ d = -1)
    (hsub : ∀ i j, entry c (v (.inl i)) (v (.inl j)) = if i = j then d else s)
    (hcross : ∀ i b, entry c (v (.inl i)) (v (.inr b)) = 1)
    (haxis : ∀ b e, entry c (v (.inr b)) (v (.inr e)) = if b = e then 0 else 1) :
    (Fintype.card ι : ℤ) ^ 2 ≤ Fintype.card F := by
  have hcol (i : ι) (b : Bool) : entry c (v (.inr b)) (v (.inl i)) = 1 := by
    have hh : traceForm c (v (.inr b)) (v (.inl i)) = traceForm c (v (.inl i)) (v (.inr b)) := by
      unfold traceForm
      ring
    rw [entry, hh]
    exact hcross i b
  have hs (i : ι) :
      atRow c v (axisWeights s) (v (.inl i)) = (Fintype.card ι + 1 : ℤ) * s + d := by
    rw [atRow, Fintype.sum_sum_type, Fintype.sum_bool]
    have hid (j : ι) : entry c (v (.inl i)) (v (.inl j)) = (if i = j then d-s else 0) + s := by
      rw [hsub]
      split <;> ring
    simp only [axisWeights, Sum.elim_inl, Sum.elim_inr, hid, hcross, mul_one, one_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
    ring
  have hb (b : Bool) : atRow c v (axisWeights s) (v (.inr b)) = (Fintype.card ι : ℤ) + s := by
    rw [atRow, Fintype.sum_sum_type, Fintype.sum_bool]
    cases b <;> simp [hcol, haxis, axisWeights]
  letI : Nontrivial (ι ⊕ Bool) := ⟨.inr true, .inr false, by simp⟩
  have he := projective_energy hc h2 hF hv hv hv.nonzero (axisWeights s)
  apply axis_rounding (Int.natCast_nonneg _) hcon
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type (f := fun i =>
    (axisWeights s i : ℤ) ^ 2), Fintype.sum_bool] at he
  simp only [hs, hb] at he
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, axisWeights,
    Sum.elim_inl, Sum.elim_inr, one_pow, mul_one] at he
  have hp := Int.natCast_nonneg (Fintype.card ι)
  rcases hsign with rfl | rfl <;> rcases hdiag with rfl | rfl <;> nlinarith

end ProjectiveCharacter

#print axioms ProjectiveCharacter.projective_energy
#print axioms ProjectiveCharacter.one_block
#print axioms ProjectiveCharacter.two_blocks
#print axioms ProjectiveCharacter.axis_bound
