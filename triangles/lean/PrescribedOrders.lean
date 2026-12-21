import CyclotomicParts

/-!
# Exact orders of odd-valuation primes

Write k = 2^i 3^j. For every 0 ≤ l ≤ j, some odd-valuation
prime in the first factor has order 8*2^i*3^l for r/s.
-/

namespace TriangleArticle.Prescribed

variable {r s k p i j ℓ : ℕ}

def ratio (r s p : ℕ) : ZMod p := (r:ZMod p) * (s:ZMod p)⁻¹

private theorem not_two (hp : 3 < p) : (2:ZMod p) ≠ 0 := by
  intro he
  have h : p ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp (by norm_num; exact he)
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  omega

private theorem minus_iff (h : Pair r s) (hk : 0 < k) (hp : p.Prime)
    (ht : 3 < p) (hu : ¬p ∣ s) :
    (ratio r s p)^(4*k) = -1 ↔ p ∣ mainPart r s k := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs : (s:ZMod p) ≠ 0 := fun he => hu ((ZMod.natCast_eq_zero_iff ..).mp he)
  rw [← ZMod.natCast_eq_zero_iff]
  have he := congrArg (fun t : ℕ => (t:ZMod p)) (h.main hk).2.2.2
  push_cast at he
  unfold ratio
  rw [← div_eq_mul_inv,div_pow,div_eq_iff (pow_ne_zero _ hs),neg_one_mul,
    ← add_eq_zero_iff_eq_neg,← he,mul_eq_zero]
  exact or_iff_right (not_two ht)

private theorem full_order (h : Pair r s) (hk : 0 < k) (hp : p.Prime)
    (hd : p ∣ mainPart r s k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ k → q=2 ∨ q=3)
    (ht : ∀ m : ℕ, k=m*3 → ¬p ∣ mainPart r s m) :
    orderOf (ratio r s p) = 8*k := by
  letI : Fact p.Prime := ⟨hp⟩
  have h3 := large_three h hk hp hd
  have hu := (units h hk hp hd).2
  have hh := (minus_iff h hk hp h3 hu).mpr hd
  have h₂ : (ratio r s p)^(4*k) ≠ 1 := by
    intro he
    rw [he] at hh
    exact not_two h3 (by linear_combination hh)
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · rw [show 8*k=4*k*2 by omega,pow_mul,hh]
    ring
  intro q hq hqd
  have htq : q=2 ∨ q=3 := by
    rcases hq.dvd_mul.mp hqd with h8|hdiv
    · have hq2 := hq.dvd_of_dvd_pow (n:=3) (m:=2) h8
      exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one)
    · exact hs q hq hdiv
  rcases htq with rfl|rfl
  · rw [show 8*k/2=4*k by omega]
    exact h₂
  · obtain ⟨m,hm⟩ := (Nat.prime_three.dvd_mul.mp hqd).resolve_left (by decide)
    have hkm : k=m*3 := hm.trans (Nat.mul_comm ..)
    have hm' : 0 < m := by omega
    intro he
    rw [show 8*k/3=8*m by omega] at he
    apply ht m hkm
    apply (minus_iff h hm' hp h3 hu).mp
    rw [show 4*k=8*m+4*m by omega,pow_add,he,one_mul] at hh
    exact hh

private theorem allowed (i j q : ℕ) (hq : q.Prime) (hd : q ∣ 2^i*3^j) :
    q=2 ∨ q=3 := by
  rcases hq.dvd_mul.mp hd with h|h
  · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp
      (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one)
  · exact Or.inr (((Nat.dvd_prime Nat.prime_three).mp
      (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one)

/-- The witnesses for smaller exponents survive with their original orders. -/
theorem orders (h : Pair r s) (i j ℓ : ℕ) (hℓ : ℓ ≤ j) :
    ∃ p, Witness p (mainPart r s (2^i*3^j)) ∧ orderOf (ratio r s p)=8*(2^i*3^ℓ) := by
  induction j with
  | zero =>
    have : ℓ=0 := by omega
    subst ℓ
    have hk : 0 < 2^i*3^0 := by positivity
    obtain ⟨hp,_,hn,_⟩ := h.main hk
    obtain ⟨p,hp⟩ := odd_prime hp hn
    refine ⟨p,hp,full_order h hk hp.1 hp.2.1 (allowed i 0) ?_⟩
    intro m he
    have hd : 3 ∣ 2^i := by rw [pow_zero,mul_one] at he; rw [he]; exact dvd_mul_left _ _
    exact False.elim ((by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  | succ j ih =>
    let k := 2^i*3^j
    have hk : 0 < k := by unfold k; positivity
    have he : 2^i*3^(j+1) = k*3 := by unfold k; rw [pow_succ,mul_assoc]
    have hc := extra_coprime h hk
    have hd := extra_product h hk
    by_cases hlt : ℓ ≤ j
    · obtain ⟨p,w,ho⟩ := ih hlt
      refine ⟨p,?_,ho⟩
      rw [he,hd]
      exact w.multiply hc (h.new_piece hk).1
    have hj : ℓ=j+1 := by omega
    subst ℓ
    obtain ⟨hpos,hn⟩ := h.new_piece hk
    obtain ⟨p,w⟩ := odd_prime hpos hn
    have wh : Witness p (mainPart r s (2^i*3^(j+1))) := by
      rw [he,hd,mul_comm (mainPart r s k)]
      exact w.multiply hc.symm (h.main hk).1
    refine ⟨p,wh,full_order h (by positivity) w.1 wh.2.1 (allowed i (j+1)) ?_⟩
    intro m hm
    have heq : m=k := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (hm.symm.trans he)
    subst m
    exact fun hdiv => Nat.not_coprime_of_dvd_of_dvd w.1.one_lt hdiv w.2.1 hc

theorem order_divides (h : Pair r s) (hk : 0 < k) (w : Witness p (mainPart r s k)) :
    orderOf (ratio r s p) ∣ p-1 := by
  letI : Fact p.Prime := ⟨w.1⟩
  obtain ⟨hr,hs⟩ := units h hk w.1 w.2.1
  have h₁ : (r:ZMod p) ≠ 0 := fun he => hr ((ZMod.natCast_eq_zero_iff ..).mp he)
  have h₂ : (s:ZMod p) ≠ 0 := fun he => hs ((ZMod.natCast_eq_zero_iff ..).mp he)
  exact ZMod.orderOf_dvd_card_sub_one (mul_ne_zero h₁ (inv_ne_zero h₂))

end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.orders
#print axioms TriangleArticle.Prescribed.order_divides
