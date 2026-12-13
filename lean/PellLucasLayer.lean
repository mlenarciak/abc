import PellLucasTorus

/-!
Prime-power layers for index primes outside the Pell radicand.
The only Diophantine input in the nonsquare argument is stated
explicitly as a hypothesis. See Note 85.
-/

namespace PellLucasSymbols

variable (u : ℕ) {p q a : ℕ}

theorem prime_avoids_powers (hp : p.Prime) (ho : Odd p) (hN : ¬p ∣ u ^ 2 + 1)
    (a : ℕ) : ¬p ∣ S u (p ^ a) := by
  intro hd
  obtain ⟨d, hside, hr⟩ := rank_at_prime u hp ho hN
  have hc : p.Coprime d := by
    rcases hside with hm | hm
    · apply Nat.Coprime.of_dvd_right hm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have := hp.two_le
      have := Nat.le_of_dvd (show 0 < p-1 by omega) h
      omega
    · exact Nat.Coprime.of_dvd_right hm (by simp)
  have he := (hc.pow_left a).symm.eq_one_of_dvd ((hr _).mpr hd)
  have h1 := (hr 1).mp (by rw [he])
  exact hp.not_dvd_one (by simpa using h1)

/-- Every prime dividing the layer enters exactly at this index. -/
theorem exterior_rank (hp : p.Prime) (ho : Odd p) (hN : ¬p ∣ u ^ 2 + 1)
    (hq : q.Prime) (hqd : q ∣ S (tracePart u (p ^ a)) p) :
    ¬q ∣ (u ^ 2 + 1) * S u (p^a) ^ 2 ∧ q % 4 = 1 ∧ p^(a+1) < q ∧
    (p^(a+1) ∣ q-1 ∨ p^(a+1) ∣ q+1) ∧ (∀ r : ℕ, p^(a+1) ∣ r ↔ q ∣ S u r) := by
  have hn : q ∣ S u (p ^ (a+1)) := by
    rw [pow_succ, S_composition u ho.pow]
    exact dvd_mul_of_dvd_right hqd _
  have hne : q ≠ p := fun e => prime_avoids_powers u hp ho hN _ (e ▸ hn)
  have hf := last_step_away _ hp hq hne hqd
  rw [norm_odd u ho.pow] at hf
  have hqN := fun h => hf (dvd_mul_of_dvd_left h _)
  have hqY : ¬q ∣ S u (p ^ a) :=
    fun h => hf (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _)
  obtain ⟨d, hside, hr⟩ := rank_at_prime u hq ((S_odd u ho.pow).of_dvd_nat hn) hqN
  have he : d = p^(a+1) := by
    have hh := (hr _).mpr hn
    refine Nat.dvd_antisymm hh ?_
    rw [pow_succ] at hh
    exact full_power hp hh (mt (hr _).mp hqY) (by rw [pow_succ])
  subst d
  have h4 := one_mod_four u hq ho.pow hn
  refine ⟨hf, h4, ?_, hside, hr⟩
  have hgt : 1 < p ^ (a+1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  rcases lower_bound hq h4 ho.pow hside with h | h <;> omega

/-- The particular quartic uniqueness statement needed from
Chen and Voutier. This is a hypothesis, with the published
argument cited in Note 85. -/
def QuarticUniqueness : Prop :=
  ∀ v x z : ℕ, 1 < v → 0 < x → 0 < z → x ^ 2 + 1 = (v ^ 2 + 1) * z ^ 4 → z = 1

private theorem large_term (hu : 1 < u) (hp : p.Prime) (ho : Odd p) :
    1 < S u p := by
  have hp2 := hp.two_le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = (k+1)+2 := by
    have := Nat.odd_iff.mp ho
    exact ⟨p-3, by omega⟩
  have hpos : 0 < Y u (k+1) := by
    have hodd : Odd (k+1) := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp ho; omega
    have hs := (S_odd u hodd).pos
    rw [← S_cast]
    exact_mod_cast hs
  rw [hk]
  zify
  rw [Y_step]
  have hnn := (coeff_nonneg u k).2
  have huu : (1 : ℤ) < u := by exact_mod_cast hu
  have hpos2 : 0 < Y u (k+1+1) := by
    change 0 < Y u (k+2)
    rw [Y_step]
    positivity
  nlinarith

theorem nonsquare_from_quartic (hD : QuarticUniqueness) (hu : 1 < u) (hp : p.Prime)
    (ho : Odd p) : ¬IsSquare (S u p) := by
  rintro ⟨z, hz⟩
  have ht := large_term u hu hp ho
  have he : tracePart u p ^ 2 + 1 = (u ^ 2 + 1) * z ^ 4 := by
    rw [norm_odd u ho, hz]
    ring
  have hlarge : 1 < z := by nlinarith
  have hz0 : 0 < z := by omega
  have hxx : 1 < (u ^ 2 + 1) * z ^ 4 := one_lt_mul_of_lt_of_le
    (by nlinarith) (one_le_pow₀ (by omega))
  have hx : 0 < tracePart u p := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at he
    omega
  exact hlarge.ne' (hD _ _ _ hu hx hz0 he)

/-- Reading the outside product when the prime-to-radicand part
is already written as a square times a squarefree number. -/
theorem outside_of_factor {m c z : ℕ} (hm : Odd m) (hc : Squarefree c)
    (he : S u m = c * z ^ 2)
    (hoff : ∀ q : ℕ, q.Prime → q ∣ S u m → ¬q ∣ u ^ 2 + 1) :
    outsideProduct u m = c := by
  have hm0 := (S_odd u hm).pos.ne'
  have hcz : c * z ^ 2 ≠ 0 := he ▸ hm0
  have hc0 := left_ne_zero_of_mul hcz
  have hv : ∀ q : ℕ, Odd ((S u m).factorization q) ↔ Odd (c.factorization q) := by
    intro q
    rw [he, Nat.factorization_mul hc0 (right_ne_zero_of_mul hcz), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    simp only [Nat.odd_iff]
    omega
  have hs : outsideSet u m = c.primeFactors := by
    ext q
    rw [outsideSet, Finset.mem_filter, hv, Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, -, -⟩, -, hodd⟩
      refine ⟨hp, ?_, hc0⟩
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at hodd
      simp at hodd
    · rintro ⟨hp, hd, -⟩
      have hd' : q ∣ S u m := he.symm ▸ dvd_mul_of_dvd_left hd _
      exact ⟨⟨hp, hd', hm0⟩, hoff q hp hd', by rw [Nat.factorization_eq_one_of_squarefree hc hp hd]; decide⟩
  rw [outsideProduct, hs, Nat.prod_primeFactors_of_squarefree hc]

theorem five_stable (h5 : 5 ∣ u ^ 2 + 1) {h : ℕ} (hh : Odd h) :
    5 ∣ tracePart u h ^ 2 + 1 := by
  rw [norm_odd u hh]
  exact dvd_mul_of_dvd_left h5 _

/-- Only the case of one prime times a square requires a character
estimate at a new layer. -/
theorem exterior_product_step (hp : p.Prime) (ho : Odd p) (hN : ¬p ∣ u ^ 2 + 1)
    (hns : ¬IsSquare (S (tracePart u (p ^ a)) p))
    (single : ∀ q z : ℕ, q.Prime → S (tracePart u (p ^ a)) p = q * z ^ 2 →
      (p^(a+1)) ^ 2 ≤ q) :
    (p^(a+1)) ^ 2 ≤ outsideProduct (tracePart u (p ^ a)) p := by
  let v := tracePart u (p ^ a)
  obtain ⟨c, z, he, hc⟩ := Nat.sq_mul_squarefree (S v p)
  have heq : S v p = c * z ^ 2 := by rw [← he, mul_comm c]
  have hdiv : c ∣ S v p := heq.symm ▸ dvd_mul_right _ _
  have hoff : ∀ q : ℕ, q.Prime → q ∣ S v p → ¬q ∣ v ^ 2 + 1 := by
    intro q hq hqd
    unfold v
    rw [norm_odd u ho.pow]
    exact (exterior_rank u hp ho hN hq hqd).1
  change _ ≤ outsideProduct v p
  rw [outside_of_factor v ho hc heq hoff]
  by_contra! hsmall
  have hc1 : 1 < c := by
    have hc0 := ne_zero_of_dvd_ne_zero (S_odd v ho).pos.ne' hdiv
    by_contra! hn
    apply hns
    refine ⟨z, ?_⟩
    rw [heq, show c = 1 by omega, one_mul, pow_two]
  have hfac : ∀ t : ℕ, 1 < t → t ∣ c → p^(a+1) < t := by
    intro t ht htd
    have hf := Nat.minFac_dvd t
    have hdq := hf.trans (htd.trans hdiv)
    have hdata := exterior_rank u hp ho hN (Nat.minFac_prime ht.ne') hdq
    exact hdata.2.2.1.trans_le (Nat.le_of_dvd (by omega) hf)
  have hprime : c.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨hc1, ?_⟩
    rintro r hr hlt ⟨b, hb⟩
    have hb' : 1 < b := by
      by_contra! h
      interval_cases b <;> simp_all
    have hr' := hfac r hr ⟨b, hb⟩
    have ht := hfac b hb' (by rw [hb]; exact dvd_mul_left _ _)
    rw [hb, pow_two] at hsmall
    exact hsmall.not_ge (Nat.mul_le_mul hr'.le ht.le)
  exact hsmall.not_ge (single c z hprime heq)

/-- The prime-power bound outside the radicand follows by multiplying
the step bounds with the exact outside products. -/
theorem exterior_product_power (hp : p.Prime) (ho : Odd p) (hN : ¬p ∣ u ^ 2 + 1)
    (hns : ∀ a : ℕ, ¬IsSquare (S (tracePart u (p ^ a)) p))
    (single : ∀ a q z : ℕ, q.Prime → S (tracePart u (p ^ a)) p = q * z ^ 2 →
      (p^(a+1)) ^ 2 ≤ q) (a : ℕ) :
    layerProduct (p ^ a) ≤ outsideProduct u (p ^ a) := by
  rw [layerProduct_pow hp]
  induction a with
  | zero => simp [outsideProduct, outsideSet]
  | succ a ih =>
    have hc := hp.coprime_iff_not_dvd.mpr (prime_avoids_powers u hp ho hN a)
    rw [pow_succ p a, outside_composition u ho.pow ho hc]
    refine le_trans ?_ (Nat.mul_le_mul ih (exterior_product_step u hp ho hN (hns a) (single a)))
    rw [← pow_mul, ← pow_add, show (a+1)*(a+1+1) = a*(a+1)+(a+1)*2 by ring]

end PellLucasSymbols

#print axioms PellLucasSymbols.prime_avoids_powers
#print axioms PellLucasSymbols.exterior_rank
#print axioms PellLucasSymbols.nonsquare_from_quartic
#print axioms PellLucasSymbols.exterior_product_step
#print axioms PellLucasSymbols.exterior_product_power
