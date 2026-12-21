import SharpTriangle

/-!
# Classification of the failures of the bound with constant one

For coprime m,n with at most one nonsquarefree factor besides the
least factor, a failure is equivalent to an explicit power of two
or to the single pair (2,1). This describes the observed exceptions
without a search over triangle heights.
-/

namespace SharpTriangle

open UniqueFactorizationMonoid
open Carrier (L a b full hits)
variable {m n : ℕ}

def Miss (m n : ℕ) : Prop := radical (M m n) < W m n ^ 2

def Candidates (m n : ℕ) : Prop :=
  (m = 2 ∧ n = 1) ∨ (m = 1 ∧ ∃ k : ℕ, 3*n+1 = 2^k ∨ 3*n+2 = 2^k)

/-- There is exactly one factor divisible by 4, even without any
squarefreeness condition. -/
theorem one_four (hc : m.Coprime n) : (hits 4 m n).card = 1 := by
  have aux : ∀ i j : Fin 4, (i.val%2 ≠ 0 ∨ j.val%2 ≠ 0) →
      (hits 4 i j).card = 1 := by decide
  have red : hits 4 m n = hits 4 (m%4) (n%4) := by
    ext i
    simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dvd_iff_mod_eq_zero,L]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (b i),Nat.add_mod (a i*(m%4))]
    simp [Nat.mul_mod]
  have sep : m%2 ≠ 0 ∨ n%2 ≠ 0 := by
    by_contra! h
    exact Nat.not_coprime_of_dvd_of_dvd Nat.prime_two.one_lt
      (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2) hc
  rw [red]
  refine aux ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ ?_
  change m%4%2 ≠ 0 ∨ n%4%2 ≠ 0
  omega

private theorem two_rad {a : ℕ} (h : 0 < a) (r : radical a = 2) :
    ∃ k : ℕ, a = 2^k := by
  have hd := Nat.dvd_radical_pow_self h.ne'
  rw [r] at hd
  obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k,he⟩

private theorem four_of_large {a : ℕ} (h : 2 < a) (r : radical a = 2) : 4 ∣ a := by
  obtain ⟨k,rfl⟩ := two_rad (by omega) r
  have hk : 2 ≤ k := by by_contra! he; interval_cases k <;> norm_num at h
  exact pow_dvd_pow 2 hk

private theorem almost_free (ha : Allowed m n) :
    ∃ t j : Fin 6, t ≠ j ∧ L m n t = min m n ∧
      ∀ i : Fin 6, i ≠ t → i ≠ j → Squarefree (L m n i) := by
  obtain ⟨t,j,ht,h⟩ := ha
  by_cases e : t = j
  · subst j
    obtain ⟨k,hk⟩ := exists_ne t
    exact ⟨t,k,hk.symm,ht,fun i hi _ => h i hi hi⟩
  exact ⟨t,j,e,ht,h⟩

private theorem product_eq (hm : 0 < m) (hn : 0 < n)
    {t j : Fin 6} (hne : t ≠ j)
    (hs : ∀ i : Fin 6, i ≠ t → i ≠ j → Squarefree (L m n i)) :
    full m n * radical (L m n t) * radical (L m n j) =
    P m n * L m n t * L m n j := by
  have each (i : Fin 6) :
      L m n i * (if i=t then radical (L m n t) else 1) *
        (if i=j then radical (L m n j) else 1) =
      radical (L m n i) * (if i=t then L m n t else 1) *
        (if i=j then L m n j else 1) := by
    by_cases hit : i=t
    · subst i
      simp only [if_neg hne,↓reduceIte]
      ring
    by_cases hij : i=j
    · subst i
      simp only [if_neg hit,↓reduceIte]
      ring
    simp only [if_neg hit,if_neg hij,mul_one]
    exact Nat.dvd_antisymm ((hs i hit hij).isRadical.dvd_radical (line_pos hm hn i).ne')
      radical_dvd_self
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simpa only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,↓reduceIte,
    full,P] using h

private theorem miss_iff (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    Miss m n ↔ P m n < 2 * U m n ^ 2 := by
  have hd : 0 < d m n := by rw [divisor hc]; split <;> decide
  rw [exact_product hm hn hc, show U m n = W m n * d m n from (height ..).symm,
    mul_pow, mul_comm (W m n ^ 2), ← mul_assoc, Nat.mul_lt_mul_left (by positivity)]
  rfl

/-- After cancellation a failure forces an inequality in the two free
radicals, with all nonexceptional primes eliminated. -/
private theorem shortfall (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    {t j : Fin 6} (hne : t ≠ j) (ht : L m n t = min m n)
    (hs : ∀ i : Fin 6, i ≠ t → i ≠ j → Squarefree (L m n i))
    (h : Miss m n) :
    (2*m+3*n)*V m n * (radical (min m n) * radical (L m n j)) <
      2 * U m n * min m n * L m n j := by
  have he := product_eq hm hn hne hs
  rw [ht,full_eq] at he
  have hp := (miss_iff hm hn hc).mp h
  have hp' := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hp
    (by omega : 0 < min m n)) (line_pos hm hn j)
  rw [← he] at hp'
  apply Nat.lt_of_mul_lt_mul_left (a := U m n)
  convert hp' using 1 <;> ring

private theorem small_radicals {j : Fin 6}
    (h : (2*m+3*n)*V m n * (radical (min m n) * radical (L m n j)) <
      2 * U m n * min m n * L m n j) :
    radical (min m n) * radical (L m n j) ≤ 5 := by
  have hh := Nat.mul_le_mul_right (L m n j) (large_min m n)
  have he := Nat.mul_le_mul_left (V m n) (line_le m n j)
  have hz : 3 * (radical (min m n) * radical (L m n j)) < 16 := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2*m+3*n)*V m n)
    linarith only [h,hh,he]
  omega

/-- Failure forces the unique multiple of 4 to have radical 2. -/
theorem unique_power (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (ha : Allowed m n) (miss : Miss m n) :
    ∃ j : Fin 6, 4 ∣ L m n j ∧ radical (L m n j) = 2 := by
  obtain ⟨t,j,hne,ht,hs⟩ := almost_free ha
  have hr := small_radicals (shortfall hm hn hc hne ht hs miss)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [one_four hc]; decide : 0 < (hits 4 m n).card)
  have hi4 := (Finset.mem_filter.mp hi).2
  have he : i=t ∨ i=j := by
    by_contra! hn'
    exact (Nat.squarefree_iff_prime_squarefree.mp (hs i hn'.1 hn'.2) 2 Nat.prime_two) hi4
  have hle : radical (L m n i) ≤ 5 := by
    rw [← ht] at hr
    rcases he with rfl|rfl
    · exact (Nat.le_mul_of_pos_right _ (Nat.radical_pos _)).trans hr
    · exact (Nat.le_mul_of_pos_left _ (Nat.radical_pos _)).trans hr
  have hd : 2 ∣ radical (L m n i) :=
    (dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible
      (line_pos hm hn i).ne').mpr ((by decide : 2 ∣ 4).trans hi4)
  have ne : ¬4 ∣ radical (L m n i) :=
    (Nat.squarefree_iff_prime_squarefree.mp squarefree_radical 2 Nat.prime_two)
  exact ⟨i,hi4,by omega⟩


private theorem min_one (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (ha : Allowed m n) (h : Miss m n) : min m n = 1 := by
  obtain ⟨t,j,hne,ht,hs⟩ := almost_free ha
  have hh := shortfall hm hn hc hne ht hs h
  have hr := small_radicals hh
  have hl : min m n ≤ L m n j := by fin_cases j <;> simp [L,a,b]; omega
  by_contra hw
  have hw2 : 2 ≤ min m n := by omega
  have hwr := Nat.two_le_radical_iff.mpr hw2
  have hjr := Nat.two_le_radical_iff.mpr (hw2.trans hl)
  have he1 : radical (min m n) = 2 := by
    have := (Nat.mul_le_mul_left (radical (min m n)) hjr).trans hr
    omega
  have he2 : radical (L m n j) = 2 := by rw [he1] at hr; omega
  have htwo : min m n = 2 := by
    by_contra h3
    have h4 : 4 ∣ L m n t := ht.symm ▸ four_of_large (by omega : 2 < min m n) he1
    have h5 : 4 ∣ L m n j := four_of_large (by omega) he2
    exact hne (Finset.card_le_one.mp (one_four hc).le t
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h4⟩) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h5⟩))
  have hUV : V m n < U m n := by
    rw [he1,he2,htwo] at hh
    have hj := Nat.mul_le_mul_left (U m n) (line_le m n j)
    apply Nat.lt_of_mul_lt_mul_left (a := 2*m+3*n)
    linarith only [hh,hj]
  have hsmall : m+n ≤ 6 := by
    by_contra! hsum
    have hu : U m n ≤ V m n := by
      unfold U V
      rcases (min_eq_iff.mp htwo) with h2|h2
      · obtain ⟨rfl,_⟩ := h2
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ n)
        rw [hk]
        zify
        apply sub_nonneg.mp
        ring_nf
        positivity
      · obtain ⟨rfl,_⟩ := h2
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ m)
        rw [hk]
        zify
        apply sub_nonneg.mp
        ring_nf
        positivity
    exact (not_lt.mpr hu) hUV
  have hp : ¬ (2 ∣ m ∧ 2 ∣ n) :=
    fun h => Nat.not_coprime_of_dvd_of_dvd Nat.prime_two.one_lt h.1 h.2 hc
  have cases : (m=2 ∧ n=3) ∨ (m=3 ∧ n=2) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ne : ¬Miss 2 3 := by unfold Miss; rw [Nat.radical_eq_prod_primeFactors]; decide +kernel
    exact ne h
  · have ne : ¬Allowed 3 2 := by unfold Allowed; decide +kernel
    exact ne ha

private theorem to_candidates (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (ha : Allowed m n) (h : Miss m n) : Candidates m n := by
  have hw := min_one hm hn hc ha h
  obtain ⟨t,j,hne,ht,hs⟩ := almost_free ha
  have hh := shortfall hm hn hc hne ht hs h
  have hr := small_radicals hh
  have hj4 : 4 ∣ L m n j := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [one_four hc]; decide : 0 < (hits 4 m n).card)
    have hi4 := (Finset.mem_filter.mp hi).2
    have hit : i ≠ t := by rintro rfl; omega
    by_cases hij : i=j
    · exact hij ▸ hi4
    exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp (hs i hit hij)
      2 Nat.prime_two) hi4)
  have hj2 : radical (L m n j) = 2 := by
    have hd : 2 ∣ radical (L m n j) :=
      (dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible
        (line_pos hm hn j).ne').mpr ((by decide : 2 ∣ 4).trans hj4)
    have ne : ¬4 ∣ radical (L m n j) :=
      Nat.squarefree_iff_prime_squarefree.mp squarefree_radical 2 Nat.prime_two
    have := (Nat.le_mul_of_pos_left _ (Nat.radical_pos _)).trans hr
    omega
  have rr : radical (1:ℕ) = 1 := by simp
  rw [hw,rr,hj2] at hh
  have hlt : (2*m+3*n)*V m n < U m n*L m n j := by linarith only [hh]
  by_cases hm1 : m=1
  · subst m
    right
    refine ⟨rfl,?_⟩
    by_cases hn1 : n=1
    · exact ⟨2, Or.inl (by omega)⟩
    have hbig : n+1 < L 1 n j := by
      by_contra! hsmall
      have h1 := Nat.mul_le_mul_left (U 1 n) hsmall
      have h2 := large_min 1 n
      rw [hw] at h2
      have h3 := Nat.mul_le_mul_right (n+1) h2
      have h4 := Nat.mul_le_mul_left (V 1 n) (show 8*(n+1) ≤ 3*(2*1+3*n) by omega)
      linarith only [h1,h3,h4,hlt]
    obtain ⟨k,hk⟩ := two_rad (line_pos hm hn j) hj2
    refine ⟨k,?_⟩
    fin_cases j <;> simp [L,a,b] at hj4 hbig hk <;> omega
  · have hn1 : n=1 := by omega
    subst n
    by_cases hm2 : m=2
    · exact Or.inl ⟨hm2,rfl⟩
    by_cases hm3 : m=3
    · subst m
      have ne : ¬Allowed 3 1 := by unfold Allowed; decide +kernel
      exact False.elim (ne ha)
    have hu : L m 1 j ≤ m+3 := by fin_cases j <;> simp [L,a,b] at hj4 ⊢; omega
    have hu' := Nat.mul_le_mul_left (U m 1) hu
    have he : U m 1 * (m+3) ≤ (2*m+3*1)*V m 1 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ m)
      unfold U V
      rw [hk]
      zify
      apply sub_nonneg.mp
      ring_nf
      positivity
    exact False.elim (not_le_of_gt hlt (hu'.trans he))

private theorem full_upper (hm : 0 < m) (hn : 0 < n) (j : Fin 6) :
    P m n * L m n j ≤ full m n * radical (L m n j) := by
  have each (i : Fin 6) :
      radical (L m n i) * (if i=j then L m n j else 1) ≤
      L m n i * (if i=j then radical (L m n j) else 1) := by
    by_cases h : i=j
    · subst i; simp [mul_comm]
    · simp only [if_neg h,mul_one]
      exact Nat.radical_le_self_iff.mpr (line_pos hm hn i).ne'
  have he := Finset.prod_le_prod' (s := Finset.univ) (fun i _ => each i)
  simpa only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,↓reduceIte,
    P,full] using he

/-- Sufficiency requires no restrictions on the other marks. -/
theorem of_candidates (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (h : Candidates m n) : Miss m n := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,k,e⟩
  · unfold Miss
    rw [Nat.radical_eq_prod_primeFactors]
    decide +kernel
  obtain ⟨j,hj,hbig⟩ : ∃ j : Fin 6, L 1 n j = 2^k ∧ 3*n+1 ≤ L 1 n j := by
    rcases e with e | e
    · exact ⟨5,by simp [L,a,b]; omega,by simp [L,a,b]⟩
    · exact ⟨4,by simp [L,a,b]; omega,by simp [L,a,b]⟩
  have hr : radical (L 1 n j) ≤ 2 := by
    rw [hj]
    exact Nat.le_of_dvd (by decide)
      (radical_pow_dvd.trans (radical_dvd_self (a := (2:ℕ))))
  have hb : (2*1+3*n) * V 1 n < (3*n+1)*U 1 n := by
    unfold V U
    zify
    apply sub_pos.mp
    ring_nf
    positivity
  have hp : 0 < U 1 n := by unfold U; positivity
  apply (miss_iff hm hn hc).mpr
  apply Nat.lt_of_mul_lt_mul_right (a := L 1 n j)
  calc
    _ ≤ full 1 n * radical (L 1 n j) := full_upper hm hn j
    _ ≤ full 1 n * 2 := Nat.mul_le_mul_left _ hr
    _ = (2 * U 1 n) * ((2*1+3*n)*V 1 n) := by rw [full_eq]; ring
    _ < (2 * U 1 n) * ((3*n+1)*U 1 n) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    _ = 2 * U 1 n ^ 2 * (3*n+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbig

theorem classification (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (ha : Allowed m n) :
    Miss m n ↔ Candidates m n :=
  ⟨to_candidates hm hn hc ha, of_candidates hm hn hc⟩

end SharpTriangle
#print axioms SharpTriangle.one_four
#print axioms SharpTriangle.unique_power
#print axioms SharpTriangle.of_candidates
#print axioms SharpTriangle.classification
