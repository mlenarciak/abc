import Mathlib.Tactic

/-!
Selected finite steps of the proof for powers on an exponential grid.
The theorem on Sylvester permutations is uniform in the two degrees.
The determinant, weighted-order induction and asymptotic arguments are in
the companion note.
-/

namespace PowerGrid
open Finset

/-- Twice the integral of the positive part over an interval of length w. -/
noncomputable def potential (w x : ℝ) : ℝ :=
  (max x 0)^2 - (max (x-w) 0)^2

lemma potential_nonneg {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : 0 ≤ potential w x := by
  unfold potential
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (by linarith) le_rfl) _)

lemma potential_linear_lower {w : ℝ} (hw : 0 ≤ w) (y : ℝ) :
    2*w*y-w^2 ≤ potential w y := by
  unfold potential
  rcases le_total y 0 with hy|hy
  · rw [max_eq_right hy, max_eq_right (show y-w ≤ 0 by linarith)]
    nlinarith
  rw [max_eq_left hy]
  rcases le_total y w with h|h
  · rw [max_eq_right (show y-w ≤ 0 by linarith)]
    nlinarith [sq_nonneg (w-y)]
  rw [max_eq_left (show 0 ≤ y-w by linarith)]
  linarith

/-- A row of nonnegative cost d pays for the positive increase of
the potential created by moving the argument from y to x. -/
theorem row_bound {w x y d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hx : x-y ≤ d) :
    potential w x ≤ potential w y + 2*w*d := by
  rcases le_total x 0 with h|h
  · have hx0 : potential w x = 0 := by
      unfold potential
      rw [max_eq_right h, max_eq_right (show x-w ≤ 0 by linarith)]
      ring
    rw [hx0]
    exact add_nonneg (potential_nonneg hw _) (by positivity)
  have hl := potential_linear_lower hw y
  have hb : 2*w*(x-y) ≤ 2*w*d :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  rcases le_total w x with hxw|hxw
  · unfold potential at *
    rw [max_eq_left h,max_eq_left (show 0 ≤ x-w by linarith)]
    linarith
  have hxeq : potential w x = x^2 := by
    unfold potential
    rw [max_eq_left h,max_eq_right (show x-w ≤ 0 by linarith)]
    ring
  rw [hxeq]
  rcases le_total w y with hyw|hyw
  · nlinarith [mul_nonneg hw hd, mul_nonneg hw (sub_nonneg.mpr hyw)]
  rcases le_total y 0 with hy|hy
  · nlinarith [potential_nonneg hw y, mul_nonpos_of_nonneg_of_nonpos hw hy]
  unfold potential
  rw [max_eq_left hy, max_eq_right (show y-w ≤ 0 by linarith)]
  rcases le_total y x with hxy|hxy
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 2*w-x-y by linarith)]
  nlinarith [mul_nonneg hw hd]

lemma potential_sum (a : ℕ) {w u : ℝ} (hu : 0 ≤ u) (ha : u ≤ a*w) :
    ∑ i : Fin a, potential w (u-i.val*w) = u^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => potential w (u-j*w))]
  let T (i : ℕ) : ℝ := max (u-i*w) 0 ^ 2
  have h (i : ℕ) : potential w (u-i*w) = T i - T (i+1) := by
    unfold potential T
    push_cast
    rw [show u-((i:ℝ)+1)*w = u-i*w-w by ring]
  simp_rw [h]
  rw [sum_range_sub' T]
  unfold T
  simp [max_eq_left hu, max_eq_right (sub_nonpos.mpr ha)]

/-- Weighted resultant estimate, term by term. The row costs are measured
above the appropriate coefficient minimum. The bijection records a term
of the Sylvester determinant in ascending order of powers. -/
theorem sylvester {a b : ℕ} (σ : (Fin b ⊕ Fin a) ≃ Fin (a+b))
    {w u v : ℝ} (hw : 0 < w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : u ≤ a*w) (hb : v ≤ b*w)
    (cost : Fin b ⊕ Fin a → ℝ)
    (hn : ∀ i, 0 ≤ cost i)
    (hf : ∀ i : Fin b, u+i.val*w-(σ (.inl i)).val*w ≤ cost (.inl i))
    (hg : ∀ i : Fin a, v+i.val*w-(σ (.inr i)).val*w ≤ cost (.inr i)) :
    u*v/w ≤ ∑ i, cost i := by
  let row : Fin b ⊕ Fin a → ℝ :=
    Sum.elim (fun i => v-i.val*w) (fun i => u-i.val*w)
  let col (j : Fin (a+b)) : ℝ := u+v-j.val*w
  have hstep (i : Fin b ⊕ Fin a) :
      potential w (col (σ i)) ≤ potential w (row i) + 2*w*cost i := by
    refine row_bound hw.le (hn i) ?_
    cases i with
    | inl i =>
      change u+v-(σ (.inl i)).val*w-(v-i.val*w) ≤ cost (.inl i)
      linarith [hf i]
    | inr i =>
      change u+v-(σ (.inr i)).val*w-(u-i.val*w) ≤ cost (.inr i)
      linarith [hg i]
  have hcol : (∑ i, potential w (col (σ i))) = (u+v)^2 := by
    rw [Equiv.sum_comp σ (fun j => potential w (col j))]
    exact potential_sum _ (add_nonneg hu hv) (by push_cast; linarith)
  have hrow : (∑ i, potential w (row i)) = v^2+u^2 := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (potential_sum b hv hb) (potential_sum a hu ha)
  have htotal := sum_le_sum (s := univ) (fun i _ => hstep i)
  rw [hcol,sum_add_distrib,hrow,← mul_sum] at htotal
  exact (div_le_iff₀ hw).mpr (by linarith)


/-- If every positive weight in a support has a smaller neighbour within
distance D, an unbounded support hits each open-left interval of length D. -/
theorem hit_interval (S : ℕ → Prop) (D τ : ℕ)
    (hu : ∀ n : ℕ, ∃ l : ℕ, S l ∧ n < l)
    (hstep : ∀ l, S l → 0 < l → ∃ j, S j ∧ j < l ∧ l ≤ j + D) :
    ∃ l, S l ∧ τ < l ∧ l ≤ τ + D := by
  classical
  let l := Nat.find (hu τ)
  have hl : S l ∧ τ < l := Nat.find_spec (hu τ)
  obtain ⟨j, hj, hjl, hlj⟩ := hstep l hl.1 (by omega)
  have hmin : ¬ (S j ∧ τ < j) := Nat.find_min (hu τ) hjl
  have hjτ : j ≤ τ := le_of_not_gt (fun h => hmin ⟨hj,h⟩)
  exact ⟨l, hl.1, hl.2, by omega⟩

/-- A nonzero rational with a cleared denominator cannot have a
strictly smaller absolute value than the reciprocal denominator. -/
theorem small_tail {E : ℚ} {D : ℕ} (hD : 0 < D)
    (hint : ∃ z : ℤ, (D : ℚ) * E = z) (hsmall : |E| < 1 / D) : E = 0 := by
  obtain ⟨z, hz⟩ := hint
  have hd : (0 : ℚ) < D := by positivity
  have hb : |(z : ℚ)| < 1 := by
    rw [← hz,abs_mul,abs_of_pos hd,mul_comm]
    exact (lt_div_iff₀ hd).mp hsmall
  have hb' : |z| < 1 := by exact_mod_cast hb
  have hz0 : z = 0 := by
    rw [abs_lt] at hb'
    omega
  rw [hz0, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hd.ne'

/-- The selected term survives any tail strictly smaller in absolute
value and forces a contradiction after clearing denominators. -/
theorem tail_contradiction {lead rest : ℚ} {D : ℕ} (hD : 0 < D)
    (hlead : |rest| < |lead|)
    (hint : ∃ z : ℤ, (D : ℚ) * (lead+rest) = z)
    (hsmall : |lead+rest| < 1 / D) : False := by
  have he := small_tail hD hint hsmall
  rw [show rest = -lead by linarith, abs_neg] at hlead
  exact lt_irrefl _ hlead

/-- The strict inequality on the
argument sizes prevents a largest surviving term from cancellation
by any squared argument in the surviving list. -/
theorem no_largest_square {α : Type*} (S : Finset α) (arg : α → ℝ)
    (hpos : ∀ i ∈ S, 0 < arg i) (hsmall : ∀ i ∈ S, arg i < 1)
    (hs : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, arg j ^ 2 < arg i := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image S arg hs
  refine ⟨i, hi, fun j hj => lt_of_lt_of_le ?_ (hmax j hj)⟩
  nlinarith [mul_pos (hpos j hj) (sub_pos.mpr (hsmall j hj))]

/-- Localized divisibility descends at every positive index. -/
theorem descend_dvd (q c b H s : ℕ) (hb : 0 < b)
    (h : 1 + c * q^(2*b) ∣ q^s * H) :
    1 + c * q^(2*b) ∣ H := by
  have hd : q ∣ c * q^(2*b) := dvd_mul_of_dvd_right
    (dvd_pow_self _ (by omega)) _
  have hc : Nat.Coprime (1 + c * q^(2*b)) q := by
    exact ((Nat.coprime_add_iff_left hd).mpr (Nat.coprime_one_right q)).symm
  exact (hc.pow_right s).dvd_of_dvd_mul_left h

/-- When D is nonzero, removing the common D and squaring does
not change the divisibility test. -/
theorem square_multiple {D Y C : ℕ} (hD : 0 < D) :
    D*Y^2 ∣ D*C^2 ↔ Y ∣ C := by
  rw [Nat.mul_dvd_mul_iff_left hD]
  exact Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)

/-- If F is divisible by a nontrivial square then its positive
cofactor H is strictly too small to be a multiple of F. -/
theorem proper_removal {F H g : ℕ} (hg : 1 < g) (h : 0 < H)
    (he : F = H*g^2) : ¬ F ∣ H := by
  have hg2 : 1 < g^2 := by nlinarith
  exact Nat.not_dvd_of_pos_of_lt h (by rw [he]; exact lt_mul_of_one_lt_right h hg2)

/-- The signed root with arbitrarily long runs after borrowing. -/
theorem seven_terms (X : ℤ) :
    (X^4+3*X^3-X^2+3*X+1)^2 =
       X^8+6*X^7+7*X^6+21*X^4+7*X^2+6*X+1 := by ring
section Assignment

variable {R : Type*} [CommRing R] [IsDomain R] {p : R} {ι J : Type*}

/-- A prime occurring to a nonzero residue in the first factor
must occur again in the rest. -/
theorem prime_again {u x y : R} {k e : ℕ} (hp : Prime p) (hu : IsUnit u)
    (he : 0 < e) (hk : e < k) (h : p^e * x = u * y^k) : p ∣ x := by
  have hd : p ∣ u * y^k := by
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
  have hn : ¬ p ∣ u := fun hpu => hp.not_dvd_one (hpu.trans hu.dvd)
  obtain ⟨z, rfl⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_left hn)
  have heq : x = p^(k-e) * (u * z^k) := by
    apply mul_left_cancel₀ (pow_ne_zero e hp.ne_zero)
    rw [h, mul_pow, ← mul_assoc (p^e) (p^(k-e)), ← pow_add,
      Nat.add_sub_of_le hk.le]
    ring
  exact heq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k-e ≠ 0)) _

omit [IsDomain R] in
lemma prime_in_product (hp : Prime p) (S : Finset ι) (f : ι → R)
    (h : p ∣ ∏ i ∈ S, f i) : ∃ i ∈ S, p ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | @insert i S hi ih =>
    rw [prod_insert hi] at h
    rcases hp.dvd_or_dvd h with hi'|hS
    · exact ⟨i, mem_insert_self _ _, hi'⟩
    obtain ⟨j,hj,hj'⟩ := ih hS
    exact ⟨j,mem_insert_of_mem hj,hj'⟩

omit [IsDomain R] in
lemma bundle_primes (S : Finset ι) (P : ι → R)
    (hp : ∀ i, Prime (P i))
    (hd : ∀ i l, i ≠ l → ¬ P i ∣ P l)
    (x : R) (hx : ∀ i ∈ S, P i ∣ x) : (∏ i ∈ S, P i) ∣ x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    obtain ⟨z, rfl⟩ := hx i (mem_insert_self _ _)
    apply mul_dvd_mul_left
    apply ih
    intro l hl
    have hne : l ≠ i := fun h => hi (h ▸ hl)
    exact ((hp l).dvd_or_dvd (hx l (mem_insert_of_mem hl))).resolve_left (hd l i hne)

/-- Group distinct prime factors before evaluation. No coprimality
of their eventual numerical values is required. -/
theorem assignment [Fintype ι] [Fintype J] [DecidableEq J]
    (P : ι → R) (B : J → R) (e : ι → ℕ) (a : J → ℕ) (k : ℕ)
    (hp : ∀ i, Prime (P i)) (hd : ∀ i l, i ≠ l → ¬ P i ∣ P l)
    (he : ∀ i, 0 < e i ∧ e i < k)
    (u y : R) (hu : IsUnit u)
    (heq : (∏ i, P i ^ e i) * (∏ j, B j ^ a j) = u * y^k) :
    ∃ μ : ι → J, (∀ i, 0 < a (μ i)) ∧
                   ∀ j, (∏ i with μ i = j, P i) ∣ B j := by
  classical
  have hh (i : ι) : ∃ j, 0 < a j ∧ P i ∣ B j := by
    let C := ∏ l ∈ univ.erase i, P l ^ e l
    have heq' : P i ^ e i * (C * ∏ j, B j ^ a j) = u * y^k := by
      unfold C
      rw [← mul_assoc, mul_prod_erase _ (fun l => P l ^ e l) (mem_univ i), heq]
    have hC : ¬ P i ∣ C := by
      intro h
      obtain ⟨l,hl,hl'⟩ :=
        prime_in_product (hp i) (univ.erase i) (fun l => P l ^ e l) h
      exact hd i l (mem_erase.mp hl).1.symm ((hp i).dvd_of_dvd_pow hl')
    have h := prime_again (hp i) hu (he i).1 (he i).2 heq'
    obtain ⟨j,_,hj⟩ := prime_in_product (hp i) univ (fun j => B j ^ a j)
      (((hp i).dvd_or_dvd h).resolve_left hC)
    refine ⟨j, Nat.pos_of_ne_zero ?_, (hp i).dvd_of_dvd_pow hj⟩
    intro hz
    rw [hz,pow_zero] at hj
    exact (hp i).not_dvd_one hj
  choose μ hμ hμ' using hh
  refine ⟨μ,hμ,fun j => bundle_primes _ P hp hd _ ?_⟩
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact hμ' i

end Assignment

end PowerGrid
