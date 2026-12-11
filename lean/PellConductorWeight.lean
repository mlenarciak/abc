import PellLucasSupported

/-!
Prime products in the conductor formula for integral simplest
quartics. This file proves the arithmetic identities after the
number field computation in Note 86.
-/

namespace PellLucasSymbols

variable (u : ℕ) {n p d a : ℕ}

/-- An odd prime of the radicand occurs in each odd-index Pell
coefficient to exactly its multiplicity in the index. -/
theorem old_multiplicity (hp : p.Prime) (ho : Odd p) (hd : p ∣ u ^ 2 + 1)
    (hn : Odd n) : (S u n).factorization p = n.factorization p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpn : p ∣ n
    · obtain ⟨k, hk⟩ := hpn
      have hkodd := hn.of_dvd_nat (show k ∣ n by rw [hk]; exact dvd_mul_left _ _)
      have hlt : k < n := by
        rw [hk]
        exact lt_mul_of_one_lt_left hkodd.pos hp.one_lt
      have hn' : p ∣ tracePart u k ^ 2 + 1 := by
        rw [norm_odd u hkodd]
        exact dvd_mul_of_dvd_left hd _
      have ht := (S_odd (tracePart u k) ho).pos.ne'
      obtain ⟨hp1, hp2⟩ := valuation_one _ hp ho hn'
      have hlow := (hp.pow_dvd_iff_le_factorization ht).mp
        (show p^1 ∣ S (tracePart u k) p by simpa)
      have hhigh := mt (hp.pow_dvd_iff_le_factorization ht).mpr hp2
      have he : (S (tracePart u k) p).factorization p = 1 := by omega
      rw [hk, mul_comm p k, S_composition u hkodd,
        Nat.factorization_mul (S_odd u hkodd).pos.ne' ht,
        Nat.factorization_mul hkodd.pos.ne' hp.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        he, ih k hlt hkodd, hp.factorization_self]
    · have hnot : ¬p ∣ S u n := by
        intro h
        have hmul := ((S_index_mod u hd hn.pos).dvd_iff (dvd_refl _)).mp h
        have hu := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hmul).resolve_left hpn)
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hu (by decide : 2 ≠ 0))).mpr hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot, Nat.factorization_eq_zero_of_not_dvd hpn]

/-- Primes away from d at which the coefficient has odd valuation.
Here d will be the squarefree radicand, divisible by two. -/
def weightSet (d a : ℕ) := a.primeFactors.filter (fun q => ¬q ∣ d ∧ Odd (a.factorization q))

def weight (d a : ℕ) := ∏ q ∈ weightSet d a, q

private theorem mem_weight {q : ℕ} (ha : a ≠ 0) :
    q ∈ weightSet d a ↔ q.Prime ∧ ¬q ∣ d ∧ Odd (a.factorization q) := by
  rw [weightSet, Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
  rintro ⟨hq, hd, he⟩
  have hqa : q ∣ a := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at he
    simp at he
  exact ⟨⟨hq, hqa, ha⟩, hd, he⟩

def toggles (d a n : ℕ) := a.primeFactors.filter (fun q => ¬q ∣ d ∧ Odd (n.factorization q))

private theorem away_coefficient {q : ℕ} (hN : u ^ 2 + 1 = d * a ^ 2)
    (hq : q ∈ outsideSet u n) : ¬q ∈ a.primeFactors := by
  intro h
  have hn := (Finset.mem_filter.mp hq).2.1
  apply hn
  rw [hN]
  exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h) (by decide : 2 ≠ 0)) _

theorem weight_support (hN : u ^ 2 + 1 = d * a ^ 2) (hd : 2 ∣ d) (hn : Odd n) :
    weightSet d (a * S u n) =
      outsideSet u n ∪ (weightSet d a \ toggles d a n) ∪ (toggles d a n \ weightSet d a) := by
  have ha : a ≠ 0 := by intro h; simp [h] at hN
  have ht := (S_odd u hn).pos.ne'
  ext q
  change q ∈ weightSet d (a * S u n) ↔
    q ∈ weightSet (u ^ 2 + 1) (S u n) ∪ (weightSet d a \ toggles d a n) ∪
      (toggles d a n \ weightSet d a)
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_weight (Nat.mul_ne_zero ha ht),
    mem_weight ha, mem_weight ht, toggles, Finset.mem_filter, Nat.mem_primeFactors,
    Nat.factorization_mul ha ht, Finsupp.add_apply]
  by_cases hp : q.Prime
  case neg => simp [hp]
  by_cases hqd : q ∣ d
  · have hqN : q ∣ u ^ 2 + 1 := hN.symm ▸ dvd_mul_of_dvd_left hqd _
    simp [hqd, hqN]
  by_cases hqa : q ∣ a
  · have hqN : q ∣ u ^ 2 + 1 := hN.symm ▸
      dvd_mul_of_dvd_right (dvd_pow hqa (by decide : 2 ≠ 0)) _
    have hqo : Odd q := hp.odd_of_ne_two (fun h => hqd (h.symm ▸ hd))
    rw [old_multiplicity u hp hqo hqN hn]
    simp [hp, hqd, hqa, hqN, ha, Nat.odd_iff]
    omega
  · have hqN : ¬q ∣ u ^ 2 + 1 := by
      rw [hN]
      exact fun he => hqa (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp he).resolve_left hqd))
    simp [hp, hqd, hqa, hqN, Nat.factorization_eq_zero_of_not_dvd hqa]

/-- Exact gain and loss, stated with no rational division. -/
theorem weight_change (hN : u ^ 2 + 1 = d * a ^ 2) (hd : 2 ∣ d) (hn : Odd n) :
    weight d (a * S u n) * (∏ q ∈ weightSet d a ∩ toggles d a n, q) =
      weight d a * outsideProduct u n * (∏ q ∈ toggles d a n \ weightSet d a, q) := by
  let W := weightSet d a
  let T := toggles d a n
  have hw : W ⊆ a.primeFactors := Finset.filter_subset _ _
  have ht : T ⊆ a.primeFactors := Finset.filter_subset _ _
  have hdis : Disjoint (outsideSet u n) (W \ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq h
    exact away_coefficient u hN hq (hw (Finset.mem_sdiff.mp h).1)
  have hdis' : Disjoint (outsideSet u n ∪ (W \ T)) (T \ W) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq h
    obtain ⟨hqt, hqw⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp hq with hq | hq
    · exact away_coefficient u hN hq (ht hqt)
    · exact hqw (Finset.mem_sdiff.mp hq).1
  have hi := Finset.prod_sdiff (f := id) (Finset.inter_subset_left (s₁ := W) (s₂ := T))
  rw [Finset.sdiff_inter_self_left] at hi
  simp only [id_eq] at hi
  unfold weight outsideProduct
  rw [weight_support u hN hd hn, Finset.prod_union hdis', Finset.prod_union hdis]
  change ((∏ x ∈ outsideSet u n, x) * (∏ x ∈ W \ T, x) * (∏ x ∈ T \ W, x)) *
    (∏ x ∈ W ∩ T, x) = (∏ x ∈ W, x) * (∏ x ∈ outsideSet u n, x) * (∏ x ∈ T \ W, x)
  rw [← hi]
  ring

/-- The factor lost from the old conductor always divides the
radical of the common part of the old coefficient and the index. -/
theorem weight_loss (hN : u ^ 2 + 1 = d * a ^ 2) (hd : 2 ∣ d) (hn : Odd n) :
    weight d a * outsideProduct u n ∣
      weight d (a * S u n) * ∏ q ∈ (a.gcd n).primeFactors, q := by
  have hs : (weightSet d a ∩ toggles d a n) ⊆ (a.gcd n).primeFactors := by
    intro q hq
    obtain ⟨hqa, ht⟩ := Finset.mem_inter.mp hq
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqa).1
    have hqn : q ∣ n := by
      by_contra h
      have hv := (Finset.mem_filter.mp ht).2.2
      rw [Nat.factorization_eq_zero_of_not_dvd h] at hv
      simp at hv
    exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hdiv hqn, by simp [hn.pos.ne']⟩
  have hi : (∏ q ∈ weightSet d a ∩ toggles d a n, q) ∣ ∏ q ∈ (a.gcd n).primeFactors, q :=
    by apply Finset.prod_dvd_prod_of_subset; exact hs
  refine dvd_trans ?_ (mul_dvd_mul (dvd_refl _) hi)
  rw [weight_change u hN hd hn]
  exact dvd_mul_right _ _

private theorem weight_new_prime {f : ℕ} (hp : p.Prime) (hf : ¬p ∣ f) (hpd : ¬p ∣ d) :
    weight d (p*f) = p * weight d f ∧ p ∈ weightSet d (p*f) := by
  have hf0 : f ≠ 0 := by intro h; exact hf (h ▸ dvd_zero _)
  have he : weightSet d (p*f) = insert p (weightSet d f) := by
    ext q
    rw [mem_weight (Nat.mul_ne_zero hp.ne_zero hf0), Finset.mem_insert, mem_weight hf0,
      Nat.factorization_mul hp.ne_zero hf0, Finsupp.add_apply]
    by_cases h : q = p
    · subst q
      simp [hp, hpd, Nat.factorization_eq_zero_of_not_dvd hf]
    · rw [hp.factorization]
      simp [h]
  have hnot : p ∉ weightSet d f :=
    fun h => hf (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  unfold weight
  rw [he, Finset.prod_insert hnot]
  exact ⟨rfl, Finset.mem_insert_self _ _⟩

private theorem toggles_power {f k : ℕ} (hp : p.Prime) (hf : ¬p ∣ f) (hpd : ¬p ∣ d) :
    toggles d (p*f) (p^k) = if Odd k then {p} else ∅ := by
  have hf0 : f ≠ 0 := by intro h; exact hf (h ▸ dvd_zero _)
  ext q
  rw [toggles, Finset.mem_filter, hp.factorization_pow]
  by_cases h : q = p
  · subst q
    have hm := Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p f, Nat.mul_ne_zero hp.ne_zero hf0⟩
    split <;> simp_all
  · split <;> simp [h]

/-- At the index p^k of a removed square prime with p not dividing
the smaller cofactor, the old p is present exactly for even k. -/
theorem removed_power_weight {f k : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 2 ∣ d)
    (hN : u ^ 2 + 1 = d * (p*f)^2) (hf : ¬p ∣ f) (hpd : ¬p ∣ d) :
    weight d (p*f*S u (p^k)) =
      (if Odd k then 1 else p) * weight d f * outsideProduct u (p^k) := by
  obtain ⟨hw, hm⟩ := weight_new_prime hp hf hpd
  have he := weight_change u hN hd (show Odd (p^k) from ho.pow)
  rw [hw, toggles_power hp hf hpd] at he
  by_cases h : Odd k
  · have hi : weightSet d (p*f) ∩ {p} = {p} :=
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hm)
    have hs : {p} \ weightSet d (p*f) = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hm)
    rw [if_pos h, hi, hs, Finset.prod_empty, mul_one, Finset.prod_singleton] at he
    rw [if_pos h, one_mul]
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [he]
    ring
  · simpa [h] using he

end PellLucasSymbols

#print axioms PellLucasSymbols.old_multiplicity
#print axioms PellLucasSymbols.weight_change
#print axioms PellLucasSymbols.weight_loss
#print axioms PellLucasSymbols.removed_power_weight
