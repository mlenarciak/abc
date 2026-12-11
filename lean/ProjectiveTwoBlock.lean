import ProjectiveCharacterEnergy

/-!
Prime-power bounds from two families of projective character rows.
The first family has positive off-diagonal entries. The second family
has a common sign on differences prime to p. A divisibility count gives
a lower bound on each absolute row sum even at a proper prime power.
-/

namespace ProjectiveCharacter

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p a P : ℕ} [NeZero P] {c : F} {v w : Fin P → F × F} {d s : ℤ}

private theorem bad_card (hp : 0 < p) (hP : P = p ^ (a+1)) (i : Fin P) :
    (Finset.univ.filter fun j : Fin P => p ∣ (i-j).val).card ≤ p^a := by
  let f (j : Fin P) := (i-j).val / p
  apply le_trans _ (Finset.card_range (p^a)).le
  apply Finset.card_le_card_of_injOn f
  · intro j _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [← pow_succ, ← hP]
    exact (i-j).isLt
  · intro j hj k hk he
    have hjp := (Finset.mem_filter.mp hj).2
    have hkp := (Finset.mem_filter.mp hk).2
    apply (sub_right_inj (a := i)).mp
    apply Fin.ext
    rw [← Nat.div_mul_cancel hjp, ← Nat.div_mul_cancel hkp]
    exact congrArg (· * p) he

omit [NeZero P] in
private theorem first_row
    (hdiag : ∀ i, entry c (v i) (v i) = d)
    (hoff : ∀ i j, i ≠ j → entry c (v i) (v j) = 1) (i : Fin P) :
    atRow c v (fun _ => 1) (v i) = (P : ℤ) - 1 + d := by
  have he (j : Fin P) : entry c (v i) (v j) = 1 + if i = j then d - 1 else 0 := by
    by_cases h : i = j
    · subst j; simp [hdiag]
    · simp [hoff i j h, h]
  simp only [atRow, he, mul_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

private theorem signed_entry (hs : s = 1 ∨ s = -1) (x y : F × F) :
    -1 ≤ s * entry c x y := by
  unfold entry
  by_cases h : traceForm c x y = 0
  · simp [h]
  · rcases hs with rfl | rfl <;> rcases quadraticChar_dichotomy h with h' | h' <;>
      norm_num [h']

private theorem second_row (hp : 0 < p) (hP : P = p ^ (a+1)) (hs : s = 1 ∨ s = -1)
    (hzero : ∀ i, entry c (w i) (v i) = 0)
    (hgood : ∀ i j, ¬p ∣ (i-j).val → entry c (w i) (v j) = s) (i : Fin P) :
    (P : ℤ) - 2 * ↑(p ^ a) + 1 ≤ s * atRow c v (fun _ => 1) (w i) := by
  have h (j : Fin P) :
      1 - 2 * (if p ∣ (i-j).val then (1 : ℤ) else 0) + (if i = j then 1 else 0) ≤
        s * entry c (w i) (v j) := by
    by_cases hij : i = j
    · subst j
      simp [hzero]
    · rw [if_neg hij, add_zero]
      by_cases hj : p ∣ (i-j).val
      · rw [if_pos hj]
        norm_num
        exact signed_entry hs _ _
      · rw [if_neg hj, hgood i j hj]
        rcases hs with rfl | rfl <;> norm_num
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at hsum
  rw [Finset.sum_boole] at hsum
  simp only [atRow, mul_one]
  have hc := bad_card hp hP i
  omega

private theorem arithmetic {q : ℕ}
    (hp : p = 3 ∨ 5 ≤ p) (hP : P = p ^ (a+1)) (hd : d = 1 ∨ d = -1)
    (h3 : p = 3 → d = 1 ∨ (q % 8 = 5 ∧ (q % P = 1 ∨ q % P = P - 1) ∧ (P = 3 → 9 ≤ q)))
    (he : ((P : ℤ) - 1 + d)^2 + ((P : ℤ) - 2 * ↑(p^a) + 1)^2 ≤ q) :
    P ^ 2 ≤ q := by
  rcases hd with rfl | rfl
  · have hh : (P : ℤ) ^ 2 ≤ q := by nlinarith [sq_nonneg ((P : ℤ) - 2 * ↑(p^a) + 1)]
    exact_mod_cast hh
  rcases hp with rfl | hp
  · obtain ⟨h8, hm, hsmall⟩ := (h3 rfl).resolve_left (by decide)
    have hpk : (P : ℤ) = 3 * ↑(3^a : ℕ) := by
      rw [hP, pow_succ, mul_comm]
      push_cast
      ring
    have hc : P = 3 ∨ P = 9 ∨ P = 27 ∨ 81 ≤ P := by
      rcases a with _ | _ | _ | a
      · exact Or.inl (by simpa using hP)
      · exact Or.inr (Or.inl (by simpa using hP))
      · exact Or.inr (Or.inr (Or.inl (by simpa using hP)))
      · right; right; right
        rw [hP]
        exact Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ a+3+1 by omega)
    rcases hc with rfl | rfl | rfl | hlarge
    · simpa using hsmall rfl
    · have hq : (65 : ℤ) ≤ q := by norm_num at he hpk; nlinarith
      norm_num
      omega
    · have hq : (725 : ℤ) ≤ q := by norm_num at he hpk; nlinarith
      norm_num
      omega
    · have hh : (P : ℤ) ^ 2 ≤ q := by
        have hsq := congrArg (fun z : ℤ => z^2) hpk
        have hsq' := congrArg (fun z : ℤ => z * P) hpk
        have h81 : (81 : ℤ) ≤ P := by omega
        nlinarith [sq_nonneg ((P : ℤ) - 81)]
      exact_mod_cast hh
  · have hp0 : 0 < p := by omega
    have hk : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp0
    have hpk : 5 * p ^ a ≤ P := by
      rw [hP, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hp
    have hb : 3 * (P : ℤ) + 5 ≤ 5 * ((P : ℤ) - 2 * ↑(p^a) + 1) := by omega
    have hsq := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ 3 * P + 5) hb
    have h5 : (5 : ℤ) ≤ P := by omega
    have hh : (P : ℤ) ^ 2 ≤ q := by nlinarith [sq_nonneg ((P : ℤ) - 5)]
    exact_mod_cast hh

/-- Two-block bound for a prime-power length. At p = 3, either the
diagonal is positive or the field size satisfies the given congruences
and the exceptional field of order five has been excluded at P = 3. -/
theorem two_block_power
    (hc : c ≠ 0) (h2 : (2 : F) ≠ 0) (hF : ringChar F ≠ 2)
    (hp : p = 3 ∨ 5 ≤ p) (hP : P = p ^ (a+1))
    (hsep : Separate (Sum.elim v w)) (hd : d = 1 ∨ d = -1) (hs : s = 1 ∨ s = -1)
    (hdiag : ∀ i, entry c (v i) (v i) = d)
    (hoff : ∀ i j, i ≠ j → entry c (v i) (v j) = 1)
    (hzero : ∀ i, entry c (w i) (v i) = 0)
    (hgood : ∀ i j, ¬p ∣ (i-j).val → entry c (w i) (v j) = s)
    (h3 : p = 3 → d = 1 ∨ (Fintype.card F % 8 = 5 ∧
        (Fintype.card F % P = 1 ∨ Fintype.card F % P = P - 1) ∧
        (P = 3 → 9 ≤ Fintype.card F))) :
    P ^ 2 ≤ Fintype.card F := by
  have hp0 : 0 < p := by omega
  have hPk : P = p * p ^ a := by rw [hP, pow_succ, mul_comm]
  have h3k : 3 * p^a ≤ P := by
    rw [hPk]
    exact Nat.mul_le_mul_right _ (by omega)
  have hk : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp0
  letI : Nontrivial (Fin P) :=
    ⟨0, ⟨1, by omega⟩, by intro he; have := congrArg Fin.val he; simp at this⟩
  letI : Nontrivial (Fin P ⊕ Fin P) := ⟨.inl 0, .inr 0, by simp⟩
  have hv : Separate v := by
    intro i j hij
    exact hsep (.inl i) (.inl j) (by simpa)
  have hb (i : Fin P) :
      ((P : ℤ) - 2 * ↑(p^a) + 1)^2 ≤ atRow c v (fun _ => 1) (w i) ^ 2 := by
    have h := second_row hp0 hP hs hzero hgood i
    have hsq := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ P - 2 * ↑(p^a) + 1) h
    rcases hs with rfl | rfl <;> simpa only [one_mul, neg_one_mul, neg_mul_neg, pow_two] using hsq
  let A : ℤ := (P : ℤ) - 1 + d
  let B : ℤ := (P : ℤ) - 2 * ↑(p ^ a : ℕ) + 1
  have he := two_blocks (ι := Fin P) (κ := Fin P) (v := v) (w := Sum.elim v w) hc h2 hF hv hsep hsep.nonzero Finset.univ
    A B
    (fun i => by change _ ≤ atRow c v (fun _ => 1) (v i) ^ 2; rw [first_row hdiag hoff])
    (fun i _ => hb i)
  simp only [A, B, Finset.card_univ, Fintype.card_fin] at he
  apply arithmetic hp hP hd h3
  apply (mul_le_mul_iff_right₀ (show (0 : ℤ) < P by omega)).mp
  rwa [mul_add, mul_comm (P : ℤ) (Fintype.card F : ℤ)]

end ProjectiveCharacter

#print axioms ProjectiveCharacter.two_block_power
