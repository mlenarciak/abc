import ProjectiveCharacterEnergy

/-!
Quadratic subgroup bound in the split case of Note 84. On a multiplicative
subgroup of odd order m, suppose χ(1+x) is constant away from x = 1.
The projective character matrix, including the two isotropic lines,
then forces m² ≤ q in a field of cardinality q ≡ 1 modulo 4.
-/

namespace ProjectiveCharacter

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

private def pair (a b : F) : F × F := ((a + b) / 2, (a - b) / 2)

omit [Fintype F] [DecidableEq F] in
private theorem pair_trace (h2 : (2 : F) ≠ 0) (a b c d : F) :
    traceForm 1 (pair a b) (pair c d) = a * d + b * c := by
  dsimp only [traceForm, pair]
  field_simp
  ring

omit [Fintype F] [DecidableEq F] in
private theorem pair_det (h2 : (2 : F) ≠ 0) (a b c d : F) (h : a * d ≠ b * c) :
    (pair a b).1 * (pair c d).2 ≠ (pair a b).2 * (pair c d).1 := by
  intro he
  apply h
  dsimp only [pair] at he
  field_simp at he
  apply mul_left_cancel₀ h2
  linear_combination -he

private def lines (g : F) : Fin m ⊕ Bool → F × F
  | .inl i => pair (g ^ i.val) (g ^ i.val)⁻¹
  | .inr true => pair 1 0
  | .inr false => pair 0 1

omit [Fintype F] [DecidableEq F] in
private theorem ratio_index {g : F} (hg : g ≠ 0) (hor : orderOf g = m)
    (ho : Odd m) {i j : Fin m} (h : i ≠ j) :
    ∃ r : ℕ, g ^ i.val * (g ^ j.val)⁻¹ = g ^ r ∧ ¬m ∣ r * 2 := by
  let r := i.val + (m - j.val)
  have he : g ^ i.val * (g ^ j.val)⁻¹ = g ^ r := by
    apply mul_right_cancel₀ (pow_ne_zero j.val hg)
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero j.val hg), mul_one, ← pow_add,
      show r + j.val = i.val + m by omega, pow_add, show g ^ m = 1 by rw [← hor, pow_orderOf_eq_one], mul_one]
  refine ⟨r, he, ?_⟩
  intro hdiv
  have hd := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_right hdiv
  obtain ⟨k, hk⟩ := hd
  apply h
  apply Fin.ext
  rcases k with _ | _ | k
  · rw [mul_zero] at hk
    omega
  · simp only [zero_add, mul_one] at hk
    omega
  · change r = m * (k + 2) at hk
    have := Nat.mul_le_mul_left m (show 2 ≤ k + 2 by omega)
    omega

omit [Fintype F] [DecidableEq F] in
private theorem distinct_lines {g : F} (hg : g ≠ 0) (hor : orderOf g = m)
    (ho : Odd m) (h2 : (2 : F) ≠ 0) : Separate (lines (m := m) g) := by
  rintro (i | b) (j | d) h
  · have hij : i ≠ j := by simpa using h
    obtain ⟨r, hr, hdiv⟩ := ratio_index hg hor ho hij
    apply pair_det h2
    intro he
    apply hdiv
    rw [← hor, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hr, pow_two]
    nth_rw 1 [he]
    field_simp
  · cases d <;> apply pair_det h2 <;> simp [hg]
    exact Ne.symm (pow_ne_zero _ hg)
  · cases b <;> apply pair_det h2 <;> simp [hg]
    exact Ne.symm (pow_ne_zero _ hg)
  · cases b <;> cases d <;> first | exact (h rfl).elim | (apply pair_det h2; simp)

private theorem odd_power_char {g : F} (hg : g ≠ 0) (hor : orderOf g = m) (ho : Odd m) :
    quadraticChar F g = 1 := by
  rcases quadraticChar_dichotomy hg with he | he
  · exact he
  · have hx : quadraticChar F (g ^ m) = 1 := by
      rw [← hor, pow_orderOf_eq_one, map_one]
    rw [map_pow, he, ho.neg_one_pow] at hx
    omega

private theorem inverse_char {g : F} (hg : g ≠ 0) (hx : quadraticChar F g = 1) :
    quadraticChar F g⁻¹ = 1 := by
  have h := map_mul (quadraticChar F) g g⁻¹
  rw [mul_inv_cancel₀ hg, map_one, hx, one_mul] at h
  exact h.symm

private theorem subgroup_sign {g : F} (hg : g ≠ 0) (hor : orderOf g = m)
    (ho : Odd m) {s : ℤ} (h : ∀ r : ℕ, ¬m ∣ r → quadraticChar F (1 + g ^ r) = s)
    {i j : Fin m} (hij : i ≠ j) :
    quadraticChar F (g ^ i.val * (g ^ j.val)⁻¹ + (g ^ i.val)⁻¹ * g ^ j.val) = s := by
  obtain ⟨r, hr, hdiv⟩ := ratio_index hg hor ho hij
  have hrev : (g ^ i.val)⁻¹ * g ^ j.val = (g ^ r)⁻¹ := by
    rw [← hr, mul_inv, inv_inv]
  rw [hr, hrev]
  have he : g ^ r + (g ^ r)⁻¹ = (g ^ r)⁻¹ * (1 + g ^ (r * 2)) := by
    rw [pow_mul]
    field_simp
    ring
  have hchar : quadraticChar F (g ^ r) = 1 := by rw [map_pow, odd_power_char hg hor ho, one_pow]
  rw [he, map_mul, inverse_char (pow_ne_zero _ hg) hchar, one_mul, h _ hdiv]

/-- A constant quadratic character of 1+x on the nonidentity elements
of an odd-order cyclic subgroup forces at least the square of its order
in a finite field of cardinality one modulo four. -/
theorem split_subgroup_bound {g : F} (hg : g ≠ 0) (hor : orderOf g = m)
    (ho : Odd m) (h2 : (2 : F) ≠ 0) (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 1)
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : ∀ r : ℕ, ¬m ∣ r → quadraticChar F (1 + g ^ r) = s) :
    m ^ 2 ≤ Fintype.card F := by
  have hcon : (Fintype.card F : ℤ) % 4 = (Fintype.card (Fin m) : ℤ) ^ 2 % 4 := by
    rw [Fintype.card_fin]
    have hm : m ^ 2 % 4 = 1 := by
      obtain ⟨k, rfl⟩ := ho
      rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
      omega
    exact_mod_cast hq.trans hm.symm
  have he := axis_bound (one_ne_zero : (1 : F) ≠ 0) h2 hF (distinct_lines hg hor ho h2)
    hcon hs (quadraticChar_dichotomy h2)
  have he' : (Fintype.card (Fin m) : ℤ) ^ 2 ≤ Fintype.card F := by
    apply he
    · intro i j
      simp only [entry, lines, pair_trace h2]
      split
      · next hij =>
        subst j
        rw [mul_inv_cancel₀ (pow_ne_zero _ hg), inv_mul_cancel₀ (pow_ne_zero _ hg), one_add_one_eq_two]
      · next hij => exact subgroup_sign hg hor ho h hij
    · intro i b
      have hh : quadraticChar F (g ^ i.val) = 1 := by
        rw [map_pow, odd_power_char hg hor ho, one_pow]
      cases b
      · simp only [entry, lines, pair_trace h2, mul_one, mul_zero, add_zero, hh]
      · simp only [entry, lines, pair_trace h2, mul_zero, mul_one, zero_add]
        exact inverse_char (pow_ne_zero _ hg) hh
    · intro b d
      cases b <;> cases d <;> simp [entry, lines, pair_trace h2]
  rw [Fintype.card_fin] at he'
  exact_mod_cast he'

end ProjectiveCharacter

#print axioms ProjectiveCharacter.split_subgroup_bound
