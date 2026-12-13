import BrightPrimes

/-!
# The congruence kernel and its triangular real map

The prime exponents and the padding coordinate are indexed by
`s ⊕ Unit` for a finite set `s` of odd primes. The congruence is a
genuine homomorphism to a group of units. Finite index, determinant
and norm are computed independently of any packing input.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

def OddSet (s : Finset ℕ) : Prop := ∀ p ∈ s, Odd p

abbrev Coord (s : Finset ℕ) := (↥s) ⊕ Unit

@[simp] lemma coord_card (s : Finset ℕ) :
    Fintype.card (Coord s) = s.card + 1 := by simp [Coord]

def unpack {s : Finset ℕ} (x : Coord s → ℤ) (p : ℕ) :=
  if h : p ∈ s then x (Sum.inl ⟨p,h⟩) else 0

@[simp] lemma unpack_val {s : Finset ℕ} (x : Coord s → ℤ) (p : s) :
    unpack x p.val = x (Sum.inl p) := by simp [unpack]

lemma unpack_ne {s : Finset ℕ} {x : Coord s → ℤ} (hx : x ≠ 0) :
    (∃ p ∈ s, unpack x p ≠ 0) ∨ x (.inr ()) ≠ 0 := by
  by_contra! h
  apply hx
  funext i
  rcases i with p | ⟨⟩
  · simpa only [unpack_val, Pi.zero_apply] using h.1 p p.property
  · exact h.2

abbrev UnitsMod (s : Finset ℕ) := (ZMod (2 ^ modulus s))ˣ

def primeUnit {s : Finset ℕ} (ho : OddSet s) (p : s) : UnitsMod s :=
  ZMod.unitOfCoprime p.val ((Nat.coprime_two_right.mpr (ho p p.property)).pow_right _)

def congruence {s : Finset ℕ} (ho : OddSet s) :
    (Coord s → ℤ) →+ Additive (UnitsMod s) where
  toFun x := Additive.ofMul (∏ p : s, primeUnit ho p ^ x (.inl p))
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul 1
    simp
  map_add' x y := by
    change Additive.ofMul _ = Additive.ofMul
      ((∏ p : s, primeUnit ho p ^ x (.inl p)) * (∏ p : s, primeUnit ho p ^ y (.inl p)))
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

lemma index_bound {s : Finset ℕ} (ho : OddSet s) (hne : s.Nonempty) :
    (congruence ho).ker.index ≤ 2 ^ (modulus s - 1) := by
  rw [AddSubgroup.index_ker]
  calc
    _ ≤ Nat.card (Additive (UnitsMod s)) :=
      Nat.card_le_card_of_injective (fun t => t.val) Subtype.val_injective
    _ = Nat.card (UnitsMod s) := Nat.card_congr Additive.toMul
    _ = 2 ^ (modulus s - 1) := by
      unfold UnitsMod
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow Nat.prime_two (modulus_pos hne)]
      simp

lemma part_cast {s : Finset ℕ} (ho : OddSet s) (z : ℕ → ℤ) :
    (part s z : ZMod (2 ^ modulus s)) =
      ↑(∏ p : s, primeUnit ho p ^ (z p).toNat) := by
  unfold part
  rw [← Finset.prod_attach s]
  simp [primeUnit]

lemma kernel_mod {s : Finset ℕ} (ho : OddSet s) {x : Coord s → ℤ}
    (hx : x ∈ (congruence ho).ker) :
    part s (unpack x) ≡ part s (-unpack x) [MOD 2 ^ modulus s] := by
  have he : (∏ p : s, primeUnit ho p ^ x (.inl p)) = 1 :=
    congrArg Additive.toMul (AddMonoidHom.mem_ker.mp hx)
  have hsplit (p : s) : primeUnit ho p ^ x (.inl p) =
      primeUnit ho p ^ (x (.inl p)).toNat / primeUnit ho p ^ (-x (.inl p)).toNat := by
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (x (.inl p))]
    rw [zpow_sub, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  simp_rw [hsplit] at he
  rw [Finset.prod_div_distrib, div_eq_one] at he
  rw [← ZMod.natCast_eq_natCast_iff, part_cast ho, part_cast ho]
  simp only [Pi.neg_apply, unpack_val, he]

def frame (s : Finset ℕ) : Matrix (Coord s) (Coord s) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal (fun p : s => log p.val)) 0
    (Matrix.of fun (_ : Unit) (p : s) => log p.val)
    (Matrix.of fun (_ _ : Unit) => (s.card : ℝ) ^ 3)

lemma frame_det (s : Finset ℕ) :
    (frame s).det = (∏ p ∈ s, log p) * (s.card : ℝ) ^ 3 := by
  rw [frame, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_unique,
    ← Finset.prod_attach s]
  rfl

lemma frame_det_pos {s : Finset ℕ} (hs : PrimeSet s) (hne : s.Nonempty) :
    0 < (frame s).det := by
  rw [frame_det]
  have hl : 0 < ∏ p ∈ s, log p :=
    Finset.prod_pos fun p hv => log_pos (by exact_mod_cast (hs p hv).one_lt)
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  positivity

lemma frame_volume {s : Finset ℕ} (hs : PrimeSet s) (ho : OddSet s) (hne : s.Nonempty) :
    |(frame s).det| * (congruence ho).ker.index ≤ volume s := by
  have hd := frame_det_pos hs hne
  have hi : ((congruence ho).ker.index : ℝ) ≤ 2 ^ (modulus s - 1) :=
    by exact_mod_cast index_bound ho hne
  rw [abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left hi hd.le).trans ?_
  rw [frame_det, volume]
  exact le_of_eq (by ring)

def l1 {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℤ) : ℝ :=
  ∑ i, |A.mulVec (fun j => (x j : ℝ)) i|

lemma frame_length {s : Finset ℕ} (x : Coord s → ℤ) :
    l1 (frame s) x = length s (unpack x) (x (.inr ())) := by
  unfold l1 length frame mass signed
  rw [Fintype.sum_sum_type, ← Finset.sum_attach s,
    ← Finset.sum_attach s]
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    add_zero, Pi.add_apply, Matrix.mulVec_diagonal, Function.comp_apply,
    Fintype.sum_unique, unpack_val]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    rw [abs_mul, abs_of_nonneg (log_natCast_nonneg p.val), mul_comm]
  · simp [Matrix.mulVec, dotProduct, mul_comm]

end BrightABC
