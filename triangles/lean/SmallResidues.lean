import CubicClasses

/-!
# An elementary lower bound from small quadratic residues

If a nonsquare m is 1 mod 8 and is a nonzero square at every odd
prime up to B, then sf(m) > (B+1)². For a prime squarefree part,
the key map sends a lattice square to the residue field injectively.
-/

namespace TriangleArticle.SmallResidues

open FourMarks
open FreshFactor (sf)
variable {B d m p : ℕ}

private theorem small_products [Fact p.Prime] (h8 : p%8 = 1)
    (test : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → IsSquare (p:ZMod q))
    (n : ℕ) (hn : n ≤ B) : IsSquare (n:ZMod p) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    letI : Fact q.Prime := ⟨hq⟩
    by_cases h : q = 2
    · subst q
      rw [Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8)
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) h).mpr (test q hq h hn)
  | mul a b ha hb =>
    by_cases ha' : a=0
    · simp [ha']
    by_cases hb' : b=0
    · simp [hb']
    rw [Nat.cast_mul]
    exact (ha ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb')).trans hn)).mul
      (hb ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha')).trans hn))

theorem grid [Fact p.Prime] (h8 : p%8 = 1) (hlt : B < p)
    (test : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → IsSquare (p:ZMod q)) :
    (B+1)^2 ≤ p := by
  obtain ⟨w,hw⟩ := FiniteField.exists_nonsquare (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hn : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  let c (a : Fin (B+1)) : ZMod p := a.val
  have hc : Function.Injective c := by
    intro a b he
    have hu := congrArg ZMod.val he
    unfold c at hu
    rw [ZMod.val_natCast_of_lt (by omega : a.val < p),
      ZMod.val_natCast_of_lt (by omega : b.val < p)] at hu
    exact Fin.ext hu
  have diff (a b : Fin (B+1)) : IsSquare (c a-c b) := by
    unfold c
    rcases le_total b.val a.val with h|h
    · rw [← Nat.cast_sub h]
      exact small_products h8 test _ (by omega)
    rw [← neg_sub,← Nat.cast_sub h,← neg_one_mul]
    exact hn.mul (small_products h8 test _ (by omega))
  let f (z : Fin (B+1) × Fin (B+1)) := c z.1 + w*c z.2
  have hin : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨u,v⟩ e
    change c a+w*c b=c u+w*c v at e
    by_cases hb : b=v
    · subst v
      exact Prod.ext (hc (add_right_cancel e)) rfl
    have hd := sub_ne_zero.mpr (show c b ≠ c v from fun h => hb (hc h))
    have hw' : w=(c u-c a)/(c b-c v) := by
      apply (eq_div_iff hd).mpr
      linear_combination e
    exact False.elim (hw (hw' ▸ (diff u a).div (diff b v)))
  simpa only [Fintype.card_prod,Fintype.card_fin,ZMod.card,pow_two] using
    Fintype.card_le_of_injective f hin

private theorem large_factor (hd : 0 < d)
    (avoid : ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ d) (a : ℕ) (ha : a ∣ d) (hn : a ≠ 1) :
    B+1 ≤ a := by
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd hn
  have hqa' := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ha hd) hqa
  by_contra! h
  exact avoid _ hq (by omega) (hqa.trans ha)

theorem lower (hd : 0 < d) (hr : d%8=1) (hs : ¬IsSquare d)
    (avoid : ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ d)
    (test : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → IsSquare (d:ZMod q)) :
    (B+1)^2 < d := by
  have hl : 2 ≤ d := by
    by_contra! h; exact hs (by rw [show d=1 by omega]; simp)
  have hne : (B+1)^2 ≠ d := fun he => hs (he ▸ IsSquare.sq (B+1))
  apply lt_of_le_of_ne _ hne
  by_cases hp : d.Prime
  · letI : Fact d.Prime := ⟨hp⟩
    exact grid hr (large_factor hd avoid _ dvd_rfl hp.ne_one) test
  obtain ⟨a,ha,ha1,ha2⟩ := Nat.exists_dvd_of_not_prime hl hp
  obtain ⟨b,hb⟩ := ha
  have hb1 : b ≠ 1 := by intro h; rw [h,mul_one] at hb; exact ha2 hb.symm
  have h₁ := large_factor hd avoid a (by rw [hb]; exact dvd_mul_right ..) ha1
  have h₂ := large_factor hd avoid b (by rw [hb]; exact dvd_mul_left ..) hb1
  rw [hb,pow_two]
  exact Nat.mul_le_mul h₁ h₂

/-- Only residue conditions on m itself have to be checked. -/
theorem squarefree_lower (hr : m%8=1) (hs : ¬IsSquare m)
    (test : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → ¬q ∣ m ∧ IsSquare (m:ZMod q)) :
    (B+1)^2 < sf m := by
  obtain ⟨u,hu,_⟩ := TriangleKernel.representation m
  have odd : ¬2 ∣ u := by
    intro h
    have : 2 ∣ m := by rw [← hu]; exact dvd_mul_of_dvd_left (dvd_pow h (by decide)) _
    omega
  have h8 : sf m % 8 = 1 := by
    have hh : u^2 ≡ 1 [MOD 8] := by
      have hh : u ≡ 1 [MOD 8] ∨ u ≡ 3 [MOD 8] ∨ u ≡ 5 [MOD 8] ∨ u ≡ 7 [MOD 8] := by
        unfold Nat.ModEq; omega
      rcases hh with h|h|h|h <;> exact (h.pow 2).trans (by decide)
    have h := hh.mul_right (sf m)
    rw [hu,one_mul] at h
    unfold Nat.ModEq at h
    exact h.symm.trans hr
  have hns : ¬IsSquare (sf m) := fun h =>
    hs (by rw [← hu]; exact (IsSquare.sq _).mul h)
  refine lower (by omega) h8 hns ?_ ?_
  · intro q hq hl hd
    by_cases h : q = 2
    · subst q; omega
    exact (test q hq h hl).1 (hd.trans (FourMarks.sf_dvd m))
  · intro q hq h ht
    letI : Fact q.Prime := ⟨hq⟩
    obtain ⟨ha,hb⟩ := test q hq h ht
    have hh : (u:ZMod q) ≠ 0 := by
      intro hq'
      apply ha
      rw [← hu]
      exact dvd_mul_of_dvd_left (dvd_pow ((ZMod.natCast_eq_zero_iff ..).mp hq') (by decide)) _
    rw [← hu,Nat.cast_mul,Nat.cast_pow] at hb
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero 2 hh)] using (hb.div (IsSquare.sq (u:ZMod q)))

end TriangleArticle.SmallResidues

#print axioms TriangleArticle.SmallResidues.grid
#print axioms TriangleArticle.SmallResidues.lower
#print axioms TriangleArticle.SmallResidues.squarefree_lower
