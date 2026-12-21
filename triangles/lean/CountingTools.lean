import Mathlib

/-!
# Elementary counting estimates

The main parameter H is bounded by L^k. For fixed k an arbitrary
power loss in H can be obtained by taking a fixed number of factors L.
All estimates here are finite inequalities in the natural numbers.
-/

namespace TriangleCount

open Finset
open UniqueFactorizationMonoid

variable {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}

theorem byKey (f : α → β) (B : β → ℕ) (h : ∀ a ∈ s, f a ∈ t)
    (bound : ∀ j ∈ t, ∀ u : Finset α, u ⊆ s → (∀ a ∈ u, f a = j) → u.card ≤ B j) :
    s.card ≤ ∑ j ∈ t, B j := by
  have he := sum_card_fiberwise_eq_card_filter s t f
  rw [filter_true_of_mem h] at he
  rw [← he]
  exact sum_le_sum fun j hj => bound j hj _ (filter_subset _ _)
    (fun _ hx => (mem_filter.mp hx).2)

theorem uniform_key (f : α → β) (N : ℕ) (h : ∀ a ∈ s, f a ∈ t)
    (bound : ∀ j ∈ t, ∀ u : Finset α, u ⊆ s → (∀ a ∈ u, f a = j) → u.card ≤ N) :
    s.card ≤ t.card*N := by
  simpa only [sum_const,smul_eq_mul] using byKey f (fun _ => N) h bound

variable {k L H n p e : ℕ}

def divisorConstant (k : ℕ) := (k.factorial*2^k)^(2^k)

theorem constant_pos (k : ℕ) : 0 < divisorConstant k := by
  unfold divisorConstant
  exact pow_pos (Nat.mul_pos (Nat.factorial_pos _) (by positivity)) _

private theorem factor_bound (k e : ℕ) (hp : 2 ≤ p) :
    (e+1)^k ≤ (if p < 2^k then k.factorial*2^k else 1)*p^e := by
  split_ifs with h
  · calc
      _ ≤ (e+1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
      _ ≤ k.factorial*2^(e+k) := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..)
      _ = k.factorial*2^k*2^e := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
  · rw [one_mul]
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^k)^e := by rw [← pow_mul,Nat.mul_comm e k,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

/-- An elementary power-saving bound for the divisor function. -/
theorem tau_power (k : ℕ) (hn : 0 < n) :
    n.divisors.card ^ k ≤ divisorConstant k * n := by
  rw [Nat.card_divisors hn.ne',← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^k then k.factorial*2^k else 1)*p^(n.factorization p) :=
      prod_le_prod' fun p hp => factor_bound k _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k.factorial*2^k)^((n.primeFactors.filter (· < 2^k)).card)*n := by
      rw [prod_mul_distrib,← prod_filter,prod_const,← Nat.prod_primeFactors_pow_factorization hn.ne']
    _ ≤ _ := by
      have hh : n.primeFactors.filter (· < 2^k) ⊆ range (2^k) :=
        fun _ h => mem_range.mpr (mem_filter.mp h).2
      have hb := card_le_card hh
      rw [card_range] at hb
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.mul_pos (Nat.factorial_pos _) (by positivity)) hb)

theorem tau_bound (hk : 0 < k) (hn : 0 < n) (hl : n ≤ L^k) :
    n.divisors.card ≤ divisorConstant k * L := by
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  rw [mul_pow]
  exact (tau_power k hn).trans (Nat.mul_le_mul (Nat.le_self_pow hk.ne' _) hl)

theorem divisor_sum (hk : 0 < k) (hH : H ≤ L^k) :
    ∑ i ∈ Icc 1 H, H/i ≤ H*(divisorConstant k * L) := by
  let s := (Icc 1 H).sigma (fun n => Icc 1 (H/n))
  let t := (Icc 1 H).sigma (fun n => n.divisors)
  let f (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨z.2*z.1,z.1⟩
  have hc : s.card ≤ t.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,j⟩ hi
      obtain ⟨hi,hj⟩ := mem_sigma.mp hi
      obtain ⟨hi,_⟩ := mem_Icc.mp hi
      obtain ⟨hj,h⟩ := mem_Icc.mp hj
      change 0 < i at hi
      change 0 < j at hj
      have hp := Nat.mul_pos hj hi
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_div_iff_mul_le hi).mp h⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hp.ne'⟩⟩
    · rintro ⟨a,b⟩ hu ⟨c,d⟩ _ he
      have ha : 0 < a := (mem_Icc.mp (mem_sigma.mp hu).1).1
      have he₁ : b*a=d*c := congrArg Sigma.fst he
      have he₂ : a=c := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
      subst c
      rw [Nat.mul_right_cancel ha he₁]
  simp only [s,t,card_sigma,Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine hc.trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 H, divisorConstant k * L := by
      exact sum_le_sum fun i hi => tau_bound hk (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans hH)
    _ = _ := by simp

/-- Write a as a k-th power times a k-th-power-free integer.
If rad(a) divides r, the remaining integer divides r^k. -/
theorem supported_divisor {r : ℕ} (hk : 0 < k) (hn : 0 < n) (hH : n ≤ L^k)
    (hr : radical n ∣ r) : ∃ z ∈ Icc 1 L, n ∣ (r*z)^k := by
  let t := (Icc 1 L).filter (fun z => z^k ∣ n)
  have hl : 0 < L := Nat.pos_of_ne_zero (by
    intro he
    rw [he,zero_pow hk.ne'] at hH
    omega)
  have ht : t.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hl⟩,by simp⟩⟩
  let z := t.max' ht
  obtain ⟨hz,hdiv⟩ := mem_filter.mp (max'_mem _ ht)
  change z ∈ Icc 1 L at hz
  change z^k ∣ n at hdiv
  refine ⟨z,hz,?_⟩
  obtain ⟨w,hw⟩ := hdiv
  have hd : w ∣ r^k := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p j hp hd
    by_cases hj : j = 0
    · simp [hj]
    have hpw := (dvd_pow_self p hj).trans hd
    have hpn := hpw.trans (show w ∣ n from hw ▸ dvd_mul_left w (z^k))
    have hpr : p ∣ r := ((dvd_radical_iff_of_irreducible hp.prime.irreducible hn.ne').mpr hpn).trans hr
    suffices h : j ≤ k from (pow_dvd_pow _ h).trans (pow_dvd_pow_of_dvd hpr _)
    by_contra! h
    have hd' : (z*p)^k ∣ n := by
      rw [hw,mul_pow]
      exact Nat.mul_dvd_mul dvd_rfl ((pow_dvd_pow p h.le).trans hd)
    have hle := (Nat.pow_le_pow_iff_left hk.ne').mp ((Nat.le_of_dvd hn hd').trans hH)
    have hz' : 0 < z := (mem_Icc.mp hz).1
    have hmem : z*p ∈ t := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hz' hp.pos,hle⟩,hd'⟩
    exact (Nat.not_le_of_lt (lt_mul_of_one_lt_right hz' hp.one_lt)) (le_max' t _ hmem)
  rw [hw,mul_comm r z,mul_pow]
  exact Nat.mul_dvd_mul dvd_rfl hd

def supported (k L r : ℕ) := (Icc 1 L).biUnion fun z => ((r*z)^k).divisors

theorem mem_supported {r : ℕ} (hk : 0 < k) (hn : 0 < n) (hH : n ≤ L^k)
    (hr : 0 < r) (hd : radical n ∣ r) : n ∈ supported k L r := by
  obtain ⟨z,hz,h⟩ := supported_divisor hk hn hH hd
  have hp : 0 < z := (mem_Icc.mp hz).1
  exact mem_biUnion.mpr ⟨_,hz,Nat.mem_divisors.mpr ⟨h,by positivity⟩⟩

theorem card_supported {r : ℕ} (hk : 0 < k) (hr : 0 < r) (he : r ≤ L^k) :
    (supported k L r).card ≤ divisorConstant ((k+1)*k)*L^2 := by
  unfold supported
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 L, divisorConstant ((k+1)*k)*L := by
      apply sum_le_sum
      intro i hi
      have h₀ : 0 < i := (mem_Icc.mp hi).1
      apply tau_bound (by positivity) (by positivity)
      rw [pow_mul,pow_succ]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul he (mem_Icc.mp hi).2) _
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]; ring

/-- A lower bound R/C for the difference between two fractions. -/
def Gap (N D : α → ℕ) (R C : ℕ) (a b : α) : Prop :=
  R*D a*D b + C*N a*D b ≤ C*N b*D a

private theorem floor_gap {N D : α → ℕ} {R C : ℕ} {a b : α}
    (hr : 0 < R) (ha : 0 < D a) (hb : 0 < D b) (h : Gap N D R C a b) :
    C*N a/(R*D a) < C*N b/(R*D b) := by
  let j := C*N a/(R*D a)
  change j+1 ≤ _
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < R*D b)).mpr
  apply Nat.le_of_mul_le_mul_right _ ha
  have he : j*(R*D a) ≤ C*N a := Nat.div_mul_le_self _ _
  calc
    _ = R*D a*D b + (j*(R*D a))*D b := by ring
    _ ≤ R*D a*D b + C*N a*D b := Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
    _ ≤ _ := h

theorem pack (N D : α → ℕ) {R K : ℕ} (hr : 0 < R) (hrH : R ≤ H) (hk : 0 < K)
    (bounds : ∀ a ∈ s, 0 < D a ∧ N a ≤ D a)
    (sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      Gap N D R (K*H) a b ∨ Gap N D R (K*H) b a) :
    s.card ≤ 2*K*(H/R) := by
  let f (a : α) := K*H*N a/(R*D a)
  have hc : s.card ≤ (range (2*K*(H/R))).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hd,hn⟩ := bounds a ha
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < R*D a)).mpr
      have hh : 1 ≤ H/R := (Nat.le_div_iff_mul_le hr).mpr (by simpa)
      have hh' : H < (H/R+1)*R := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
      calc
        _ ≤ K*H*D a := Nat.mul_le_mul_left _ hn
        _ < K*((H/R+1)*R)*D a :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hh' hk) hd
        _ ≤ K*((2*(H/R))*R)*D a := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
        _ = _ := by ring
    · intro a ha b hb he
      by_contra hn
      rcases sep a ha b hb hn with h|h
      · exact (floor_gap hr (bounds a ha).1 (bounds b hb).1 h).ne he
      · exact (floor_gap hr (bounds b hb).1 (bounds a ha).1 h).ne he.symm
  simpa only [card_range] using hc

end TriangleCount

#print axioms TriangleCount.byKey
#print axioms TriangleCount.uniform_key
#print axioms TriangleCount.tau_power
#print axioms TriangleCount.tau_bound
#print axioms TriangleCount.divisor_sum
#print axioms TriangleCount.supported_divisor
#print axioms TriangleCount.card_supported
#print axioms TriangleCount.pack
