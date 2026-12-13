import PellLucasSupported

/-!
Descending prime powers. The lower bound at general odd indices
reduces to a bound at a single power of a prime outside the radicand.
The reduction is unconditional. See Note 85.
-/

namespace PellLucasSymbols

variable (u : ℕ)

theorem index_coprime {a h : ℕ} (hh : Odd h) (ha : Odd a)
    (hc : a.Coprime (S u h)) : (S u h).Coprime (S (tracePart u h) a) := by
  apply Nat.coprime_of_dvd
  intro q hq hqy hqv
  let v := tracePart u h
  have hn : q ∣ v ^ 2 + 1 := by
    unfold v
    rw [norm_odd u hh]
    exact dvd_mul_of_dvd_right (dvd_pow hqy (by decide : 2 ≠ 0)) _
  have hx := ((S_index_mod v hn ha.pos).dvd_iff (dvd_refl q)).mp hqv
  have hqa : ¬q ∣ a := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqy hc
  have hv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hx).resolve_left hqa)
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hv (by decide : 2 ≠ 0))).mpr hn)

theorem outside_composition {a h : ℕ} (hh : Odd h) (ha : Odd a)
    (hc : a.Coprime (S u h)) :
    outsideProduct u (h * a) = outsideProduct u h * outsideProduct (tracePart u h) a := by
  have hs := index_coprime u hh ha hc
  have hd : Disjoint (outsideSet u h) (outsideSet (tracePart u h) a) :=
    hs.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hz : ∀ {q n : ℕ}, q ∉ n.primeFactors → n.factorization q = 0 := by
    intro q n h
    by_contra hn
    exact h (Finsupp.mem_support_iff.mpr hn)
  have he : outsideSet u (h * a) = outsideSet u h ∪ outsideSet (tracePart u h) a := by
    ext q
    simp only [outsideSet, Finset.mem_filter, Finset.mem_union, S_composition u hh,
      Nat.primeFactors_mul (S_odd u hh).pos.ne' (S_odd _ ha).pos.ne',
      Nat.factorization_mul_of_coprime hs, Finsupp.add_apply, norm_odd u hh]
    by_cases hmem : q ∈ (S u h).primeFactors
    · have hnot := Finset.disjoint_left.mp hs.disjoint_primeFactors hmem
      rw [hz hnot]
      simp [hmem, hnot]
    · rw [hz hmem]
      by_cases h' : q ∈ (S (tracePart u h) a).primeFactors
      · have hp := Nat.prime_of_mem_primeFactors h'
        have hnd : ¬q ∣ S u h := fun e => hmem (Nat.mem_primeFactors.mpr
          ⟨hp, e, (S_odd u hh).pos.ne'⟩)
        simp [hmem, h', hp.dvd_mul, show ¬q ∣ S u h ^ 2 from fun e => hnd (hp.dvd_of_dvd_pow e)]
      · simp [hmem, h']
  unfold outsideProduct
  rw [he, Finset.prod_union hd]

/-- No previous term can contain a smaller index prime. This holds
even when the prime divides the initial radicand. -/
theorem descending_away {p h : ℕ} (hp : p.Prime) (ho : Odd p) (hh : Odd h)
    (hlt : ∀ r : ℕ, r.Prime → r ∣ h → p < r) : ¬p ∣ S u h := by
  intro hd
  by_cases hn : p ∣ u ^ 2 + 1
  · have hx := ((S_index_mod u hn hh.pos).dvd_iff (dvd_refl _)).mp hd
    have hu := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hx).resolve_left
      (fun he => (lt_irrefl p) (hlt p hp he)))
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hu (by decide : 2 ≠ 0))).mpr hn)
  obtain ⟨t, hside, hr⟩ := rank_at_prime u hp ho hn
  have ht := (hr h).mpr hd
  have ht1 : t ≠ 1 := by
    intro e
    have h1 := (hr 1).mp (by rw [e])
    exact hp.not_dvd_one (by simpa using h1)
  have hpt := lt_of_lt_of_le (hlt t.minFac (Nat.minFac_prime ht1)
    ((Nat.minFac_dvd t).trans ht)) (Nat.le_of_dvd (hh.of_dvd_nat ht).pos (Nat.minFac_dvd t))
  have hodd := Nat.odd_iff.mp (hh.of_dvd_nat ht)
  have := Nat.odd_iff.mp ho
  have := hp.two_le
  rcases hside with hm | hm
  · have := Nat.le_of_dvd (show 0 < p-1 by omega) hm
    omega
  · have := Nat.le_of_dvd (show 0 < p+1 by omega) hm
    omega

/-- A property of parameters preserved under every odd trace can
be used to reduce the product bound to outside prime powers only. -/
theorem descending_blocks (limit : ℕ) (good : ℕ → Prop)
    (stable : ∀ v h : ℕ, good v → Odd h → good (tracePart v h))
    (pure : ∀ v p a : ℕ, good v → p.Prime → Odd p → 0 < a → p ∣ limit → ¬p ∣ v ^ 2 + 1 →
      layerProduct (p ^ a) ≤ outsideProduct v (p ^ a))
    (hu : good u) {n : ℕ} (hn : Odd n) (hl : n ∣ limit) :
    layerProduct n ≤ outsideProduct u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · simp [hn1, layerProduct, outsideProduct, outsideSet]
    let p := n.minFac
    let a := n.factorization p
    let h := n / p ^ a
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have ho := hn.of_dvd_nat hpn
    have ha : 0 < a := (hp.pow_dvd_iff_le_factorization hn.pos.ne').mp
      (show p ^ 1 ∣ n by simpa using hpn)
    have hhn : h ∣ n := Nat.ordCompl_dvd n p
    have hh := hn.of_dvd_nat hhn
    have hcp : p.Coprime h := Nat.coprime_ordCompl hp hn.pos.ne'
    have hlt : ∀ r : ℕ, r.Prime → r ∣ h → p < r := by
      intro r hr hrh
      have he : p ≠ r := fun e => hp.coprime_iff_not_dvd.mp hcp (e.symm ▸ hrh)
      exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le (hrh.trans hhn)) he
    have haway := descending_away u hp ho hh hlt
    have hm : h * p ^ a = n := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n p)
    have hsmall : h < n := by
      have hl := Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp.one_lt ha.ne') hh.pos
      rw [mul_one, hm] at hl
      exact hl
    have hc : (p ^ a).Coprime (S u h) := (hp.coprime_iff_not_dvd.mpr haway).pow_left a
    have hbound : layerProduct (p ^ a) ≤ outsideProduct (tracePart u h) (p ^ a) := by
      by_cases hd : p ∣ tracePart u h ^ 2 + 1
      · have hs : Supported (tracePart u h) (p ^ a) := by
          intro r hr hrd
          exact (hr.dvd_of_dvd_pow hrd).trans hd
        exact (outside_supported _ ho.pow hs).2
      · exact pure _ p a (stable u h hu hh) hp ho ha (hpn.trans hl) hd
    rw [← hm, outside_composition u hh ho.pow hc, layerProduct_mul (hcp.pow_left a).symm]
    exact Nat.mul_le_mul (ih h hsmall hh (hhn.trans hl)) hbound

end PellLucasSymbols

#print axioms PellLucasSymbols.outside_composition
#print axioms PellLucasSymbols.descending_away
#print axioms PellLucasSymbols.descending_blocks
