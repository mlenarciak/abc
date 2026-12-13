import ProbeVolume

/-!
Two sets of divisors, fully accumulated on a single nonzero determinant.
The two sets of primes are allowed to overlap.
-/
namespace ProbeVolume

open Finset Matrix

variable {n : Type*} [DecidableEq n] [Fintype n]

lemma two_blocks (N : Matrix n n ℤ) (J K : Finset n)
    (disj : Disjoint J K) (a b : ℕ)
    (left : ∀ i ∈ J, ∀ j, (a:ℤ) ∣ N i j)
    (right : ∀ i ∈ K, ∀ j, (b:ℤ) ∣ N i j) :
    a^J.card * b^K.card ∣ N.det.natAbs := by
  let f (i : n) : ℤ := if i ∈ J then a else 1
  let g (i : n) : ℤ := if i ∈ K then b else 1
  have hd : ∀ i j, f i * g i ∣ N i j := by
    intro i j
    by_cases h : i ∈ J
    · simpa [f,g,h,Finset.disjoint_left.mp disj h] using left _ h j
    by_cases h' : i ∈ K
    · simpa [f,g,h,h'] using right _ h' j
    simp [f,g,h,h']
  choose A hA using hd
  have hn : N = Matrix.of (fun i j => f i * g i * (Matrix.of A) i j) := by
    ext i j
    exact hA i j
  have hf : ∏ i, f i = (a:ℤ)^J.card := by
    unfold f
    rw [prod_ite_mem, univ_inter, prod_const]
  have hg : ∏ i, g i = (b:ℤ)^K.card := by
    unfold g
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [← Int.ofNat_dvd_left, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    hn, det_mul_column, prod_mul_distrib, hf, hg]
  exact dvd_mul_right _ _

/-- Take the lcm with one common factor left in every term. -/
lemma common {ι : Type*} (s : Finset ι) (d : ι → ℕ) {n k c : ℕ} (hs : s.Nonempty)
    (div : ∀ i ∈ s, d i ^ k * c ∣ n) :
    s.lcm d ^ k * c ∣ n := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨b,hb⟩ := dvd_trans (dvd_mul_left _ (d i ^ k)) (div i hi)
  by_cases hc : c = 0
  · simp [hb,hc]
  have h : s.lcm d ^ k ∣ b := by
    refine lcm_pow_dvd _ _ _ _ fun j hj => ?_
    have hm := div j hj
    rw [hb,mul_comm (d j ^ k)] at hm
    exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hc)).mp hm
  obtain ⟨p,hp⟩ := h
  exact ⟨p, by rw [hb,hp]; ring⟩

/-- An admissible change preserves the determinant and fixes all other rows. -/
lemma representative {M : Matrix n n ℤ} {J : Finset n} {a : ℕ}
    (h : Admits M J a) :
    ∃ N : Matrix n n ℤ, N.det = M.det ∧ (∀ i ∈ J, ∀ j, (a:ℤ) ∣ N i j) ∧
      ∀ i ∉ J, N i = M i := by
  obtain ⟨N,hn,hfix,hl⟩ := h
  refine ⟨N,?_,hn,hfix⟩
  apply Int.cast_injective (α := ℚ)
  change Int.castRingHom ℚ N.det = Int.castRingHom ℚ M.det
  rw [RingHom.map_det,RingHom.map_det]
  refine replace_det _ _ Jᶜ J disjoint_compl_left ?_ hl
  intro i hi
  ext j
  change (N i j : ℚ) = (M i j : ℚ)
  rw [hfix i hi]

/-- Row differences use only the specified old rows S. -/
def Replaces (M : Matrix n n ℤ) (S K : Finset n) (b : ℕ) : Prop :=
  ∃ N : Matrix n n ℤ, (∀ i ∈ K, ∀ j, (b:ℤ) ∣ N i j) ∧
    ∀ i ∈ K, ∃ c : n → ℚ,
      (N.map (Int.castRingHom ℚ)) i =
        (M.map (Int.castRingHom ℚ)) i +
          ∑ j ∈ S, c j • (M.map (Int.castRingHom ℚ)) j

lemma both {M : Matrix n n ℤ} {S J K : Finset n} {a b : ℕ}
    (sk : Disjoint S K) (sj : Disjoint S J) (jk : Disjoint J K)
    (h : Admits M J a) (g : Replaces M S K b) :
    a ^ J.card * b ^ K.card ∣ M.det.natAbs := by
  obtain ⟨N,hn,ha,hout⟩ := representative h
  obtain ⟨D,hb,hl⟩ := g
  let L : Matrix n n ℤ := Matrix.of (fun i j => if i ∈ K then D i j else N i j)
  have old {i} (hi : i ∉ J) :
      N.map (Int.castRingHom ℚ) i = M.map (Int.castRingHom ℚ) i := by
    ext j
    change (N i j : ℚ) = (M i j : ℚ)
    rw [hout i hi]
  have same {i} (hi : i ∉ K) :
      L.map (Int.castRingHom ℚ) i = N.map (Int.castRingHom ℚ) i := by
    ext j
    simp [L,hi]
  have he : L.det = N.det := by
    apply Int.cast_injective (α := ℚ)
    change Int.castRingHom ℚ L.det = Int.castRingHom ℚ N.det
    rw [RingHom.map_det,RingHom.map_det]
    refine replace_det _ _ S K sk (fun _ hi => same hi) ?_
    intro i hi
    obtain ⟨c,hc⟩ := hl i hi
    refine ⟨c,?_⟩
    change L.map (Int.castRingHom ℚ) i =
      N.map (Int.castRingHom ℚ) i +
        ∑ j ∈ S, c j • N.map (Int.castRingHom ℚ) j
    have hlc : L.map (Int.castRingHom ℚ) i = D.map (Int.castRingHom ℚ) i := by
      ext j
      simp [L,hi]
    rw [hlc,hc,old (disjoint_right.mp jk hi)]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [old (disjoint_left.mp sj hj)]
  rw [← hn,← he]
  exact two_blocks _ J K jk a b
    (fun i hi j => by simpa [L,disjoint_left.mp jk hi] using ha i hi j)
    (fun i hi j => by simpa [L,hi] using hb i hi j)

theorem combined {ι κ : Type*} (s : Finset ι) (r : Finset κ)
    (d : ι → ℕ) (p : κ → ℕ) (ns : s.Nonempty) (nr : r.Nonempty)
    {M : Matrix n n ℤ} {S J K : Finset n}
    (sk : Disjoint S K) (sj : Disjoint S J) (jk : Disjoint J K)
    (h : ∀ i ∈ s, Admits M J (d i)) (g : ∀ l ∈ r, Replaces M S K (p l)) :
    s.lcm d ^ J.card * r.lcm p ^ K.card ∣ M.det.natAbs := by
  refine common s d ns fun i hi => ?_
  rw [mul_comm]
  refine common r p nr fun l hl => ?_
  rw [mul_comm]
  exact both sk sj jk (h i hi) (g l hl)

/-- If the replacement moduli pay for the difference rows, only the cost
of the old rows and the factorial from the determinant can remain. -/
theorem one_target {ι κ : Type*} (s : Finset ι) (r : Finset κ)
    (d : ι → ℕ) (p : κ → ℕ) (ns : s.Nonempty) (nr : r.Nonempty)
    {M : Matrix n n ℤ} {S J K : Finset n}
    (sk : Disjoint S K) (sj : Disjoint S J) (jk : Disjoint J K)
    (cover : S ∪ K ∪ J = univ) (nz : M.det ≠ 0)
    (h : ∀ i ∈ s, Admits M J (d i)) (g : ∀ l ∈ r, Replaces M S K (p l))
    (a b m : ℕ) (hb : 0 < b) (funded : b ≤ r.lcm p)
    (small : ∀ i ∈ S, ∀ j, (M i j).natAbs ≤ a)
    (diff : ∀ i ∈ K, ∀ j, (M i j).natAbs ≤ b)
    (archSmall : ∀ i ∈ J, ∀ j, (M i j).natAbs ≤ m) :
    s.lcm d ^ J.card ≤ (Fintype.card n).factorial * (a ^ S.card * m ^ J.card) := by
  have ds : Disjoint (S ∪ K) J := disjoint_union_left.mpr ⟨sj,jk.symm⟩
  have le : s.lcm d ^ J.card * r.lcm p ^ K.card ≤ M.det.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (combined s r d p ns nr sk sj jk h g)
  apply le_of_mul_le_mul_right _ (pow_pos hb K.card)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left funded _)).trans (le.trans ?_)
  refine (arch_three M S K J cover sk ds a b m small diff archSmall).trans ?_
  exact le_of_eq (by ring)

#print axioms combined
#print axioms one_target

end ProbeVolume
