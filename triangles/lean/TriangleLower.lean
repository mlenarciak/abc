import TriangleSums

/-!
# From coprime sums to exceptional triangles

The second sum has product less than one quarter the cube of its
height. Applying this bound in the dual factorization gives a
pointwise comparison without a constant. Recovering the first sum
from the ordered triangle bounds each unordered fibre by two.
-/

namespace TriangleCount

open SharpTriangle
open Triangle (S T Q)
open UniqueFactorizationMonoid
open scoped Classical

variable {m n p q X : ℕ} {t : ℝ}

theorem Dual.upper (h : Dual m n p q) (hm : 0 < m) (hn : 0 < n) :
    c m n * c p q < 2 * W m n := by
  have he : c p q*d m n = 2*m+3*n := by
    unfold c
    rw [add_mul,mul_assoc,mul_comm p,mul_comm q,h.ep,h.eq,add_comm]
  apply Nat.lt_of_mul_lt_mul_right (a := d m n)
  rw [mul_assoc,he,mul_assoc,SharpTriangle.height,c]
  linarith only [Nat.mul_pos hm hn]

theorem sum_height (hn : 0 < n) (hc : m.Coprime n) :
    W m n < c m n ^ 2 := by
  have hd : 1 ≤ d m n := by rw [divisor hc]; split <;> decide
  apply lt_of_le_of_lt (Nat.le_mul_of_pos_right (W m n) hd)
  rw [SharpTriangle.height,c]
  linarith only [sq_pos_of_pos hn]

/-- The strict height bounds in Proposition 2.2, before and after removing d. -/
theorem sum_height_bounds (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    W m n * d m n < c m n ^ 2 ∧
    3 * c m n ^ 2 < 4 * (W m n * d m n) ∧ c m n ^ 2 < 4 * W m n := by
  have hd : d m n ≤ 3 := by rw [divisor hc]; split <;> decide
  have hu : 3 * c m n ^ 2 < 4 * (W m n * d m n) := by
    rw [SharpTriangle.height,c]
    linarith only [sq_pos_of_pos hm, Nat.mul_pos hm hn]
  refine ⟨?_, hu, ?_⟩
  · rw [SharpTriangle.height,c]
    linarith only [sq_pos_of_pos hn]
  · linarith only [hu, Nat.mul_le_mul_left (W m n) hd]

theorem one_sum_ratio (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    c m n ^ 3 * radical (M m n) < W m n ^ 3 * radical (G m n) := by
  obtain ⟨p,q,h⟩ := dual hm hn hc
  have hp := h.hp
  have hq := h.hq
  have hs : 4 * radical (G p q) ≤ c p q ^ 3 := by
    have hg : 0 < G p q := by unfold G c; positivity
    apply (Nat.mul_le_mul_left 4 (Nat.le_of_dvd hg radical_dvd_self)).trans
    unfold G c
    linarith only [show 0 ≤ p^2*(p+2*q) by positivity]
  have hcub := Nat.pow_lt_pow_left (h.upper hm hn) (by decide : 3 ≠ 0)
  have hr := Nat.radical_pos (G m n)
  apply Nat.lt_of_mul_lt_mul_left (a := 8)
  calc
    _ = c m n ^ 3 * (4 * radical (G p q)) * radical (G m n) := by
      rw [show 8*(c m n^3*radical (M m n)) = 4*c m n^3*(2*radical (M m n)) by ring,
        ← h.radicals hm hn hc]; ring
    _ ≤ (c m n * c p q)^3 * radical (G m n) := by rw [mul_pow]; gcongr
    _ < (2 * W m n)^3 * radical (G m n) := Nat.mul_lt_mul_of_pos_right hcub hr
    _ = _ := by ring

/-- Each abc hit gives a strictly larger ratio on a triangle of height < c². -/
theorem hit_gain (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    c m n * radical (M m n) < W m n ^ 2 * radical (G m n) := by
  apply Nat.lt_of_mul_lt_mul_left (a := W m n)
  calc
    _ ≤ c m n ^ 2 * (c m n * radical (M m n)) :=
      Nat.mul_le_mul_right _ (sum_height hn hc).le
    _ = c m n^3 * radical (M m n) := by ring
    _ < W m n^3 * radical (G m n) := one_sum_ratio hm hn hc
    _ = _ := by ring

theorem from_small (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (ht : t ≤ 3)
    (hs : Small (2*t-3) n (m+n)) : Small t (x m n) (y m n) := by
  have hw : 0 < (W m n:ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_right
      (show 0 < W m n * d m n by rw [SharpTriangle.height]; positivity)
  have hc' : 0 < (c m n:ℝ) := by unfold c; positivity
  have hh : (W m n:ℝ) ≤ (c m n:ℝ)^2 := by exact_mod_cast (sum_height hn hc).le
  unfold Small at hs
  rw [show n+(m+n) = c m n by unfold c; omega] at hs
  change (radical (G m n):ℕ) < (c m n:ℝ)^(2*t-3) at hs
  change (radical (M m n):ℕ) < (W m n:ℝ)^t
  apply lt_of_mul_lt_mul_left _ (pow_pos hc' 3).le
  calc
    _ < (W m n:ℝ)^3 * (radical (G m n):ℕ) := by exact_mod_cast one_sum_ratio hm hn hc
    _ < (W m n:ℝ)^3 * (c m n:ℝ)^(2*t-3) := mul_lt_mul_of_pos_left hs (by positivity)
    _ = (W m n:ℝ)^(3-t) * (c m n:ℝ)^(2*t-3) * (W m n:ℝ)^t := by
      rw [mul_right_comm,← Real.rpow_add hw,sub_add_cancel]; norm_num
    _ ≤ ((c m n:ℝ)^2)^(3-t) * (c m n:ℝ)^(2*t-3) * (W m n:ℝ)^t := by
      have h := Real.rpow_le_rpow hw.le hh (sub_nonneg.mpr ht)
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast_mul hc'.le,← Real.rpow_add hc']
      norm_num [show (2:ℝ)*(3-t)+(2*t-3)=3 by ring]

def recover (z : ℕ × ℕ) : ℕ × ℕ :=
  let v := Nat.sqrt (Q z.1 z.2) + z.2
  let g := z.1.gcd v
  (z.1/g, v/g)

/-- The map from a sum to the *ordered* triangle admits an explicit left inverse. -/
theorem ordered (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    0 < x m n ∧ 0 < y m n ∧ (x m n).Coprime (y m n) ∧
    (∃ k, Q (x m n) (y m n) = k^2) ∧
    recover (x m n,y m n) = (n,m+n) := by
  have hd : 0 < d m n := by rw [divisor hc]; split <;> decide
  have hs : d m n * x m n = S (m+n) n := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ht : d m n * y m n = T (m+n) n := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hu : Q (x m n) (y m n) * d m n ^ 2 = Q (m+n) n ^ 2 := by
    rw [← (Triangle.identities (m+n) n (by omega)).1, ← hs, ← ht]
    unfold Q
    ring
  have hz : d m n ∣ Q (m+n) n := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [← hu]; exact dvd_mul_left ..)
  obtain ⟨k,hk⟩ := hz
  rw [hk,mul_pow,mul_comm (d m n ^ 2)] at hu
  have he := Nat.eq_of_mul_eq_mul_right (pow_pos hd 2) hu
  have hx : 0 < x m n := Nat.pos_of_mul_pos_left
    (show 0 < d m n * x m n by rw [hs]; unfold S; positivity)
  have hy : 0 < y m n := Nat.pos_of_mul_pos_left
    (show 0 < d m n * y m n by rw [ht,T,Nat.add_sub_cancel]; positivity)
  refine ⟨hx,hy,Nat.coprime_div_gcd_div_gcd hd,⟨k,he⟩,?_⟩
  have hyk : d m n * (k + y m n) = (2*(m+n)+n)*(m+n) := by
    rw [mul_add,← hk,ht,Q,T,Nat.add_sub_cancel]; ring
  let g := (x m n).gcd (k+y m n)
  have hg : d m n * g = 2*(m+n)+n := by
    unfold g
    rw [← Nat.gcd_mul_left,hs,hyk,S,Nat.gcd_mul_left,
      (Nat.coprime_add_self_left.mpr hc).symm.gcd_eq_one,mul_one]
  have eg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have e₁ : x m n = g*n := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [hs,S,← mul_assoc,hg]
  have e₂ : k + y m n = g*(m+n) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [hyk,← mul_assoc,hg]
  simp only [recover,he,Nat.sqrt_eq']
  change (x m n/g,(k+y m n)/g) = (n,m+n)
  rw [e₁,e₂,Nat.mul_div_cancel_left _ eg,Nat.mul_div_cancel_left _ eg]

theorem lower_subset (ht : t ≤ 3) (X : ℕ) :
    sums (2*t-3) (Nat.sqrt X) ⊆
      (exceptions t X).image recover ∪ (exceptions t X).image (fun z => recover z.swap) := by
  rintro ⟨a,b⟩ h
  simp only [sums,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
  obtain ⟨_,ha,hab,hc,hH,hs⟩ := h
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hab.le
  subst b
  rw [add_comm a m] at hc hH hs ⊢
  have hm' : 0 < m := by omega
  have hma := Nat.coprime_add_self_left.mp hc.symm
  obtain ⟨hx,hy,hxy,⟨k,hk⟩,hr⟩ := ordered hm' ha hma
  have hh : W m a ≤ X := (sum_height ha hma).le.trans
    (Nat.le_sqrt'.mp (show c m a ≤ Nat.sqrt X by unfold c; omega))
  unfold W at hh
  have ht' := from_small hm' ha hma ht hs
  apply Finset.mem_union.mpr
  rcases le_total (x m a) (y m a) with e|e
  · left
    refine Finset.mem_image.mpr ⟨(x m a,y m a),?_,hr⟩
    simp only [exceptions,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨by omega,by omega⟩,hx,e,hxy,hh,ht',k,hk⟩
  · right
    refine Finset.mem_image.mpr ⟨(y m a,x m a),?_,hr⟩
    simp only [exceptions,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    refine ⟨⟨by omega,by omega⟩,hy,e,hxy.symm,by omega,?_,k,?_⟩
    · unfold Small at ht' ⊢
      rwa [add_comm,mul_comm (y m a)]
    · rw [← hk,Q,Q]; ring

/-- At most two sums correspond to any one unordered triangle. -/
theorem count_lower (ht : t ≤ 3) (X : ℕ) :
    (sums (2*t-3) (Nat.sqrt X)).card ≤ 2*(exceptions t X).card := by
  rw [two_mul (exceptions t X).card]
  exact (Finset.card_le_card (lower_subset ht X)).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem count_hits (X : ℕ) :
    (sums 1 (Nat.sqrt X)).card ≤ 2*(exceptions 2 X).card := by
  simpa only [show (2:ℝ)*2-3=1 by norm_num] using count_lower (by norm_num : (2:ℝ) ≤ 3) X

end TriangleCount

#print axioms TriangleCount.one_sum_ratio
#print axioms TriangleCount.hit_gain
#print axioms TriangleCount.ordered
#print axioms TriangleCount.count_lower
#print axioms TriangleCount.count_hits
