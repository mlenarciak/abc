import Carrier

/-!
# Sharp endpoint for the six linear forms

Put m = u - v and n = v. The two exceptional factors allowed in the
theorem are the smaller of m,n and one freely chosen factor. The exact
constant 32/15 occurs at the triangle (5,3,7). Away from this pair,
21/10 is sharp and occurs at (16,5,19).
-/

namespace SharpTriangle

open UniqueFactorizationMonoid
open Carrier (L a b full hits)
open Triangle (S T)

variable {m n p : ℕ}

def d (m n : ℕ) := (S (m+n) n).gcd (T (m+n) n)
def x (m n : ℕ) := S (m+n) n / d m n
def y (m n : ℕ) := T (m+n) n / d m n
def W (m n : ℕ) := x m n + y m n
def M (m n : ℕ) := x m n * y m n * W m n
noncomputable def P (m n : ℕ) := ∏ i : Fin 6, radical (L m n i)

theorem line_pos (hm : 0 < m) (hn : 0 < n) (i : Fin 6) : 0 < L m n i := by
  fin_cases i <;> simp [L,a,b] <;> omega

theorem line_le (m n : ℕ) (i : Fin 6) : L m n i ≤ 2*m+3*n := by
  fin_cases i <;> simp [L,a,b] <;> omega

theorem divisor (hc : m.Coprime n) :
    d m n = if 3 ∣ m then 3 else 1 := by
  have hd : d m n ∣ 3 :=
    Triangle.gcd_dvd_three (m+n) n (by omega) (Nat.coprime_add_self_left.mpr hc)
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with e | e
  · rw [e]
    split_ifs with h
    · have h1 : 3 ∣ S (m+n) n := by unfold S; exact dvd_mul_of_dvd_left (by omega) _
      have h2 : 3 ∣ T (m+n) n := by unfold T; exact dvd_mul_of_dvd_left (by omega) _
      have : 3 ∣ d m n := Nat.dvd_gcd h1 h2
      omega
    · rfl
  · rw [e]
    split_ifs with h
    · rfl
    · have hs : 3 ∣ S (m+n) n := e ▸ (show d m n ∣ S (m+n) n from Nat.gcd_dvd_left ..)
      have ht : 3 ∣ T (m+n) n := e ▸ (show d m n ∣ T (m+n) n from Nat.gcd_dvd_right ..)
      unfold T at ht
      unfold S at hs
      rcases Nat.prime_three.dvd_mul.mp hs with h1|h1 <;>
        rcases Nat.prime_three.dvd_mul.mp ht with h2|h2 <;> omega

theorem height (m n : ℕ) : W m n * d m n = (m+n)*(m+3*n) := by
  unfold W x y
  rw [add_mul, Nat.div_mul_cancel (show d m n ∣ S (m+n) n from Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (show d m n ∣ T (m+n) n from Nat.gcd_dvd_right ..)]
  unfold S T
  simp
  ring

theorem product (m n : ℕ) : full m n = d m n ^ 3 * M m n := by
  have hs : x m n * d m n = S (m+n) n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have ht : y m n * d m n = T (m+n) n := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have e : full m n = S (m+n) n * T (m+n) n * (S (m+n) n + T (m+n) n) := by
    simp [full,L,a,b,S,T,Fin.prod_univ_succ]
    ring
  rw [e, ← hs, ← ht]
  unfold M W
  ring

private theorem scale_dvd (hc : m.Coprime n) : d m n ∣ M m n := by
  by_cases h : 3 ∣ m
  · have hd : d m n = 3 := by rw [divisor hc, if_pos h]
    have hs : x m n * 3 = (2*(m+n)+n)*n := by
      rw [← hd]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have ht : y m n * 3 = m*(m+2*n) := by
      rw [← hd]
      have h0 : y m n * d m n = T (m+n) n := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
      simpa [T, two_mul, add_assoc] using h0
    have hw := height m n
    rw [hd] at hw ⊢
    have n3 : ¬3 ∣ n := fun h' => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h h' hc
    have h9 : 9 ∣ m ∨ 9 ∣ 2*(m+n)+n ∨ 9 ∣ m+3*n := by
      have hmn : m%9 = 0 ∨ m%9 = 3 ∨ m%9 = 6 := by omega
      have hnn : n%3 = 1 ∨ n%3 = 2 := by omega
      rcases hmn with hm|hm|hm <;> rcases hnn with hn|hn <;> omega
    have aux {a b k : ℕ} (h9 : 9 ∣ a) (e : k*3 = a*b) : 3 ∣ k := by
      have hh := dvd_mul_of_dvd_left h9 b
      omega
    unfold M
    rcases h9 with hm|hn|hw'
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (aux hm ht) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (aux hn hs) _) _
    · exact dvd_mul_of_dvd_right (aux hw' (hw.trans (Nat.mul_comm ..))) _
  · rw [divisor hc, if_neg h]
    exact one_dvd _

theorem normalized_radical (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    radical (full m n) = radical (M m n) := by
  have hp : 0 < full m n := Finset.prod_pos fun i _ => line_pos hm hn i
  rw [product] at hp ⊢
  have hm0 := Nat.pos_of_mul_pos_left hp
  have hdiv : d m n ^ 3 * M m n ∣ M m n ^ 4 := by
    rw [show M m n ^ 4 = M m n ^ 3 * M m n from pow_succ _ _]
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (scale_dvd hc) _) dvd_rfl
  have h := radical_dvd_radical hdiv (by positivity)
  rw [radical_pow _ (by decide : 4 ≠ 0)] at h
  exact Nat.dvd_antisymm h (radical_dvd_radical (Nat.dvd_mul_left ..) hp.ne')


private theorem hits_mod (p m n : ℕ) :
    hits p m n = hits p (m%p) (n%p) := by
  ext i
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dvd_iff_mod_eq_zero,L]
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (b i),Nat.add_mod (a i*(m%p))]
  simp [Nat.mul_mod]

private theorem separated (hc : m.Coprime n) (hp : p.Prime) :
    m%p ≠ 0 ∨ n%p ≠ 0 := by
  by_contra! h
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_of_mod_eq_zero h.1)
    (Nat.dvd_of_mod_eq_zero h.2) hc

theorem at_two (hc : m.Coprime n) : (hits 2 m n).card = 2 := by
  have aux : ∀ i j : Fin 2, (i.val ≠ 0 ∨ j.val ≠ 0) → (hits 2 i j).card = 2 := by decide
  rw [hits_mod]
  exact aux ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    (separated hc Nat.prime_two)

theorem at_three (hc : m.Coprime n) :
    (hits 3 m n).card = if 3 ∣ m then 3 else 1 := by
  have aux : ∀ i j : Fin 3, (i.val ≠ 0 ∨ j.val ≠ 0) →
      (hits 3 i j).card = if i.val = 0 then 3 else 1 := by decide
  rw [hits_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact aux ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    (separated hc Nat.prime_three)

private theorem valuation {a : ℕ} (ha : 0 < a) (hp : p.Prime) :
    (radical a).factorization p = if p ∣ a then 1 else 0 := by
  split_ifs with hd
  · have h := (dvd_radical_iff_of_irreducible hp.prime.irreducible ha.ne').mpr hd
    exact Nat.le_antisymm (squarefree_radical.natFactorization_le_one _)
      (hp.factorization_pos_of_dvd radical_ne_zero h)
  · exact Nat.factorization_eq_zero_of_not_dvd fun h => hd (h.trans radical_dvd_self)

theorem count_hits (hm : 0 < m) (hn : 0 < n) (hp : p.Prime) :
    (P m n).factorization p = (hits p m n).card := by
  unfold P hits
  rw [Nat.factorization_prod_apply (fun _ _ => radical_ne_zero), Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => valuation (line_pos hm hn i) hp

private theorem hits_iff (hp : p.Prime) :
    0 < (hits p m n).card ↔ p ∣ full m n := by
  rw [Finset.card_pos, full, hp.prime.dvd_finsetProd_iff]
  simp [hits, Finset.Nonempty]

/-- The factor 2 is always present. Precisely when 3 divides m, it occurs
on three lines and the normalization divisor is also 3. -/
theorem exact_product (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    P m n = 2 * d m n ^ 2 * radical (M m n) := by
  rw [← normalized_radical hm hn hc]
  have hp0 : 0 < full m n := Finset.prod_pos fun i _ => line_pos hm hn i
  have hd : 0 < d m n := by rw [divisor hc]; split <;> decide
  have hP : 0 < P m n := Finset.prod_pos fun i _ => Nat.radical_pos _
  apply Nat.eq_of_factorization_eq hP.ne' (by positivity)
  intro p
  by_cases hp : p.Prime
  · rw [count_hits hm hn hp, Nat.factorization_mul (by positivity) radical_ne_zero,
      Finsupp.add_apply, valuation hp0 hp,
      Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, divisor hc]
    simp only [← hits_iff hp]
    by_cases h2 : p=2
    · subst p
      rw [at_two hc]
      split_ifs <;> norm_num <;> omega
    by_cases h3 : p=3
    · subst p
      rw [at_three hc]
      split_ifs <;> norm_num <;> omega
    have ho := Carrier.occupancy hc hp
    simp only [if_neg h2, if_neg h3] at ho
    have hn2 : ¬p ∣ 2 := by
      intro h
      have := (Nat.dvd_prime Nat.prime_two).mp h
      have := hp.one_lt
      omega
    have hn3 : ¬p ∣ 3 := by
      intro h
      have := (Nat.dvd_prime Nat.prime_three).mp h
      have := hp.one_lt
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hn2]
    have hun : (1:ℕ).factorization p = 0 := by simp
    split_ifs <;> simp only [Nat.factorization_eq_zero_of_not_dvd hn3,hun] <;> omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Only the least value and one other value may fail squarefreeness. -/
def Allowed (m n : ℕ) : Prop :=
  ∃ t j : Fin 6, L m n t = min m n ∧
    ∀ i : Fin 6, i ≠ t → i ≠ j → Squarefree (L m n i)

theorem one_allowed (j : Fin 6) (hs : ∀ i : Fin 6, i ≠ j → Squarefree (L m n i)) :
    Allowed m n := by
  by_cases h : m ≤ n
  · exact ⟨1,j,by simp [L,a,b,min_eq_left h], fun i _ hi => hs i hi⟩
  · exact ⟨0,j,by simp [L,a,b,min_eq_right (by omega : n ≤ m)], fun i _ hi => hs i hi⟩

private theorem miss_le (hm : 0 < m) (hn : 0 < n) (i : Fin 6) :
    2 * L m n i ≤ (2*m+3*n) * radical (L m n i) := by
  have hp := line_pos hm hn i
  have hu := line_le m n i
  by_cases h : L m n i = 1
  · have := Nat.mul_le_mul_left (2*m+3*n) (Nat.radical_pos (L m n i))
    omega
  · have hl := Nat.two_le_radical_iff.mpr (by omega : 2 ≤ L m n i)
    rw [mul_comm 2]
    exact Nat.mul_le_mul hu hl

/-- At the least mark we may use the better of its actual value and its
radical lower bound. Parameter k is 1 if that mark is 1, otherwise 2. -/
theorem multiply_lines (hm : 0 < m) (hn : 0 < n) (ha : Allowed m n)
    {k : ℕ} (hk : k = 1 ∨ (k = 2 ∧ 2 ≤ min m n)) :
    2 * k * full m n ≤ (2*m+3*n) * (min m n) * P m n := by
  obtain ⟨t,j,ht,hs⟩ := ha
  have hw : k ≤ radical (L m n t) := by
    rcases hk with h | ⟨h,hh⟩
    · rw [h]; exact Nat.radical_pos _
    · rw [h,ht]; exact Nat.two_le_radical_iff.mpr hh
  have each (i : Fin 6) :
      (if i=j then 2 else 1) * (if i=t then k else 1) * L m n i ≤
      (if i=j then 2*m+3*n else 1) * (if i=t then min m n else 1) * radical (L m n i) := by
    by_cases hit : i=t
    · subst i
      by_cases hj : t=j
      · subst j
        simp only [↓reduceIte]
        rw [← ht, mul_right_comm (2*m+3*n)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hw)
      · simp only [if_neg hj, ↓reduceIte, one_mul, ← ht]
        rw [mul_comm k]
        exact Nat.mul_le_mul_left _ hw
    · by_cases hij : i=j
      · simp only [if_pos hij,if_neg hit,mul_one]
        exact miss_le hm hn i
      · simp only [if_neg hit,if_neg hij,one_mul]
        exact Nat.le_of_dvd (Nat.radical_pos _)
          ((hs i hit hij).isRadical.dvd_radical (line_pos hm hn i).ne')
  have hp := Finset.prod_le_prod' (s := Finset.univ) (fun i _ => each i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
    full, P] using hp

def U (m n : ℕ) := (m+n)*(m+3*n)
def V (m n : ℕ) := m*n*(m+2*n)

theorem full_eq (m n : ℕ) : full m n = (2*m+3*n)*U m n*V m n := by
  simp [full,L,a,b,Fin.prod_univ_succ,U,V]
  ring

theorem reduced (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (ha : Allowed m n)
    {k : ℕ} (hk : k = 1 ∨ (k = 2 ∧ 2 ≤ min m n)) :
    k * U m n * V m n ≤ min m n * (d m n ^ 2 * radical (M m n)) := by
  have h := multiply_lines hm hn ha hk
  rw [full_eq, exact_product hm hn hc] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*(2*m+3*n))
  convert h using 1 <;> ring


/-- Polynomial form of U / V = 1/n + 3/(2m) + 1/(2(m+2n)). -/
theorem partial_fractions (m n : ℕ) :
    2 * U m n = 2*m*(m+2*n) + 3*n*(m+2*n) + m*n := by
  unfold U
  ring

theorem large_min (m n : ℕ) : 3 * min m n * U m n ≤ 8 * V m n := by
  have hn := min_le_right m n
  have hm := min_le_left m n
  have h1 := Nat.mul_le_mul_right (m*(m+2*n)) hn
  have h2 := Nat.mul_le_mul_right (n*(m+2*n)) hm
  have h3 := Nat.mul_le_mul_right (m*n) (show 3 * min m n ≤ m+2*n by omega)
  unfold U V
  linarith only [h1,h2,h3]

private theorem at_edge (hm : 0 < m) (hn : 0 < n) (h : 2 < m+n) :
    10 * U m n ≤ 21 * V m n := by
  unfold U V
  by_cases hn' : 2 ≤ n
  · have h1 := Nat.mul_le_mul_right (m*(m+2*n)) hn'
    have h2 := Nat.mul_le_mul_right (n*(m+2*n)) (show 1 ≤ m by omega)
    have h3 := Nat.mul_le_mul_right (m*n) (show 5 ≤ m+2*n by omega)
    linarith only [h1,h2,h3]
  · have h1 := Nat.mul_le_mul_right (m*(m+2*n)) (show 1 ≤ n by omega)
    have h2 := Nat.mul_le_mul_right (n*(m+2*n)) (show 2 ≤ m by omega)
    have h3 := Nat.mul_le_mul_right (m*n) (show 4 ≤ m+2*n by omega)
    have h4 := Nat.zero_le (m*n*(m+2*n))
    linarith only [h1,h2,h3,h4]

theorem cancel_scale {a b : ℕ} (hc : m.Coprime n)
    (h : a * U m n ^ 2 ≤ b * (d m n ^ 2 * radical (M m n))) :
    a * W m n ^ 2 ≤ b * radical (M m n) := by
  have hd : 0 < d m n := by rw [divisor hc]; split <;> decide
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hd 2)
  calc
    _ = a * (W m n * d m n) ^ 2 := by ring
    _ = a * U m n ^ 2 := by rw [height]; rfl
    _ ≤ _ := h
    _ = _ := by ring

/-- When both m and n exceed one, 4/3 suffices. -/
theorem interior (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (ha : Allowed m n) (hw : 2 ≤ min m n) :
    3 * W m n ^ 2 ≤ 4 * radical (M m n) := by
  have h := reduced hm hn hc ha (Or.inr ⟨rfl,hw⟩)
  apply cancel_scale hc
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < min m n)
  have he := Nat.mul_le_mul_right (U m n) (large_min m n)
  linarith only [he,h]

/-- Excluding m = n = 1, the constant drops to 21/10. -/
theorem outside_first (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (ha : Allowed m n) (h : 2 < m+n) :
    10 * W m n ^ 2 ≤ 21 * radical (M m n) := by
  by_cases hw : 2 ≤ min m n
  · have hb := interior hm hn hc ha hw
    linarith only [hb,Nat.radical_pos (M m n)]
  · have hr := reduced hm hn hc ha (Or.inl rfl)
    rw [show min m n = 1 by omega,one_mul,one_mul] at hr
    apply cancel_scale hc
    have hu := Nat.mul_le_mul_right (U m n) (at_edge hm hn h)
    linarith only [hu,hr]

private theorem first_value : W 1 1 = 8 ∧ radical (M 1 1) = 30 := by
  rw [Nat.radical_eq_prod_primeFactors]
  decide +kernel

/-- Sharp upper bound with the smallest factor and one other left unrestricted. -/
theorem sharp (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (ha : Allowed m n) :
    15 * W m n ^ 2 ≤ 32 * radical (M m n) := by
  by_cases h : 2 < m+n
  · have hb := outside_first hm hn hc ha h
    linarith only [hb,Nat.radical_pos (M m n)]
  · rw [show m = 1 by omega,show n = 1 by omega,first_value.1,first_value.2]
    decide +kernel

theorem equality_iff (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (ha : Allowed m n) :
    15 * W m n ^ 2 = 32 * radical (M m n) ↔ m = 1 ∧ n = 1 := by
  constructor
  · intro he
    by_cases h : 2 < m+n
    · have hb := outside_first hm hn hc ha h
      linarith only [he,hb,Nat.radical_pos (M m n)]
    · omega
  · rintro ⟨rfl,rfl⟩
    rw [first_value.1,first_value.2]
    decide +kernel

/-- The first equality case is already in the original five-squarefree class. -/
theorem attained :
    (∀ i : Fin 6, i ≠ 5 → Squarefree (L 1 1 i)) ∧ x 1 1 = 5 ∧ y 1 1 = 3 ∧
    15 * W 1 1 ^ 2 = 32 * radical (M 1 1) := by
  rw [first_value.1,first_value.2]
  decide +kernel

theorem next_attained :
    (∀ i : Fin 6, i ≠ 4 → Squarefree (L 1 2 i)) ∧ x 1 2 = 16 ∧ y 1 2 = 5 ∧
    10 * W 1 2 ^ 2 = 21 * radical (M 1 2) := by
  rw [Nat.radical_eq_prod_primeFactors]
  decide +kernel

/-- In particular this sharpens Carrier.one_triangle in the same normalization. -/
theorem five_squarefree (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (j : Fin 6) (hs : ∀ i : Fin 6, i ≠ j → Squarefree (L m n i)) :
    15 * W m n ^ 2 ≤ 32 * radical (M m n) :=
  sharp hm hn hc (one_allowed j hs)

end SharpTriangle
#print axioms SharpTriangle.exact_product
#print axioms SharpTriangle.sharp
#print axioms SharpTriangle.equality_iff
#print axioms SharpTriangle.attained
#print axioms SharpTriangle.next_attained
#print axioms SharpTriangle.five_squarefree
