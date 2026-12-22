import PowerEquivalence
import TriangleLog

/-!
# Simultaneous failure of logarithmic bounds

The quantifier on the norm base k comes before the quantifier on n.
For a ≤ b and a+b=c use the seed b², c²-b². The inequality
4xy(x+y) ≤ (x+y)³ and divisibility by the initial product avoid any
factor n. The relevant ratio on the original sum is a / rad(abc).
-/

namespace EisensteinPower

open TriangleForward (Q G)
open UniqueFactorizationMonoid
open TriangleArticle.Endpoint

variable {a b c k x y u v : ℕ}

private theorem product_le (x y : ℕ) : 4*G x y ≤ (x+y)^3 := by
  have h : 4*x*y ≤ (x+y)^2 := by
    zify
    nlinarith [sq_nonneg ((x:ℤ)-y)]
  unfold G
  convert Nat.mul_le_mul_right (x+y) h using 1 <;> ring

private theorem rad_transfer {j : ℕ} (hj : G x y = G u v * j) (hx : 0 < x)
    (hy : 0 < y) : 4 * G u v * radical (G x y) ≤ (x+y)^3 * radical (G u v) := by
  have hp : 0 < G x y := by unfold G; positivity
  rw [hj] at hp
  have ht := Nat.radical_le_self_iff.mpr (Nat.pos_of_mul_pos_left hp).ne'
  calc
    _ ≤ 4 * G u v * (radical (G u v)*j) := by
      rw [hj]
      exact Nat.mul_le_mul_left _ ((radmul _ _).trans (Nat.mul_le_mul_left _ ht))
    _ = 4 * G x y * radical (G u v) := by rw [hj]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (product_le x y)

/-- One base k for every exponent, with a bound independent of n. -/
theorem balanced_transfer (ha : 0 < a) (hab : a ≤ b)
    (cop : a.Coprime b) (e : a+b=c) :
    ∃ k : ℕ, c^2 ≤ k ∧ 3*c^4 ≤ 4*k ∧ k ≤ c^4 ∧
      ∀ n : ℕ, 0 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Q x y = k^n ∧
        a*k*radical (G x y) ≤ (x+y)^3 * radical (a*b*c) := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  obtain ⟨u,v,hu,hv,huv,h3,hs,hr,hg⟩ :=
    seed hb ha cop.symm ((Nat.add_comm ..).trans e)
  rw [Nat.mul_comm b a] at hr
  let k := Q u v
  have hlo : c^2 ≤ k := by
    rw [← hs]
    unfold k Q
    have hu' := Nat.le_self_pow (by decide : 2 ≠ 0) u
    have hv' := Nat.le_self_pow (by decide : 2 ≠ 0) v
    omega
  have hhi : k ≤ c^4 := by
    calc
      _ ≤ (u+v)^2 := (basic u v).2
      _ = _ := by rw [hs]; ring
  have hk : 1 < k := lt_of_lt_of_le
    (lt_of_lt_of_le (by omega : 1 < c) (Nat.le_self_pow (by decide) _)) hlo
  have hs' : a*k*(b+c) ≤ 4*G u v := by
    have he := Nat.pow_le_pow_left (by omega : c ≤ 2*b) 2
    calc
      _ ≤ a*c^4*(b+c) := by gcongr
      _ = a*c^2*c^2*(b+c) := by ring
      _ ≤ a*(2*b)^2*c^2*(b+c) := by gcongr
      _ = 4*G u v := by rw [hg]; ring
  let p : Pair := (u,v)
  have hq : q p = (k:ℤ) := by simp [k,p,q,Q]
  have hgp : (g p).natAbs = G u v := by
    have he : g p = (G u v:ℤ) := by simp [p,g,G]
    rw [he,Int.natAbs_natCast]
  have ht := TriangleForward.coprime huv
  have hck : k.Coprime 3 := Nat.Coprime.of_dvd_right h3 ht
  have hcg : k.Coprime (g p).natAbs := hgp.symm ▸ ht
  have hl := (basic u v).1
  rw [hs, ← pow_mul] at hl
  refine ⟨k,hlo,hl,hhi,fun n hn => ?_⟩
  obtain ⟨x,y,hx,hy,hxy,he,hG⟩ := positive_power hq hk hck hcg hn
  rw [hgp] at hG
  refine ⟨x,y,hx,hy,hxy,he,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b+c by omega)
  calc
    _ = a*k*(b+c)*radical (G x y) := by ring
    _ ≤ 4*G u v*radical (G x y) := Nat.mul_le_mul_right _ hs'
    _ ≤ (x+y)^3 * radical (G u v) := rad_transfer hG hx hy
    _ ≤ (x+y)^3 * ((b+c)*radical (a*b*c)) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

/-- For arbitrarily large common bases, no fixed logarithmic correction
works even if it is measured in the base and imposed for all n at once. -/
theorem simultaneous_log_failure (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ ∀ n : ℕ, 0 < n →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Q x y = k^n ∧
        B * Real.log (k:ℝ)^α * ((k * radical (G x y) : ℕ) : ℝ) < ((x+y:ℕ):ℝ)^3 := by
  obtain ⟨d,r,L,hd,hr,hL,hP,hN,hs⟩ := parameters α B hα hB N
  obtain ⟨a,b,c,ha,hab,cop,e,hlo,hhi,h⟩ := balanced hd hr hL hP
  obtain ⟨k,hck,_,hkc,ht⟩ := balanced_transfer ha hab.le cop e
  have hn := lt_of_lt_of_le (lt_trans hN hlo) ((Nat.le_self_pow (by decide) _).trans hck)
  have hk : 0 < k := by omega
  let P := base (d+2)
  have hp := base_pos (d+2)
  have hb : k ≤ 48*(P^L)^8 := by
    have hc : 0 < c := by omega
    calc
      _ ≤ c^4 := hkc
      _ ≤ c^8 := Nat.pow_le_pow_right hc (by decide)
      _ ≤ (P^L)^8 := Nat.pow_le_pow_left hhi _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨k,hn,fun n hpos => ?_⟩
  obtain ⟨x,y,hx,hy,hxy,he,hg⟩ := ht n hpos
  refine ⟨x,y,hx,hy,hxy,he,?_⟩
  let D := k * radical (G x y)
  have hD : 0 < D := Nat.mul_pos hk (Nat.radical_pos _)
  have hd' : L^d * D ≤ 8*P*(x+y)^3 := by
    let R := radical (a*b*c)
    have hR : 0 < R := Nat.radical_pos _
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      _ = L^d * R * D := by ring
      _ ≤ 2*P*a*D := Nat.mul_le_mul_right _ h
      _ = 2*P*(a*k*radical (G x y)) := by unfold D; ring
      _ ≤ 2*P*((x+y)^3 * R) := Nat.mul_le_mul_left _ hg
      _ ≤ 8*P*((x+y)^3 * R) := by gcongr; norm_num
      _ = _ := by ring
  simpa only [Nat.cast_pow] using log_comparison hD (hs _ hk hb) hd'

/-- Exact exponent version. The same arbitrarily large k works for all n ≥ 1. -/
theorem simultaneous_endpoint (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ ∀ n : ℕ, 0 < n →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Q x y = k^n ∧
        B * Real.log (k:ℝ)^α * (radical (G x y):ℕ) < ((x+y:ℕ):ℝ)^(3-2/(n:ℝ)) := by
  obtain ⟨k,hk,h⟩ := simultaneous_log_failure α (2*B) hα (by positivity) N
  refine ⟨k,hk,fun n hn => ?_⟩
  obtain ⟨x,y,hx,hy,hxy,he,ht⟩ := h n hn
  refine ⟨x,y,hx,hy,hxy,he,?_⟩
  let W : ℝ := ((x+y:ℕ):ℝ)
  have hw : 0 < W := by unfold W; positivity
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2*k by positivity)
  calc
    _ = 2*B * Real.log (k:ℝ)^α * ((k * radical (G x y) : ℕ) : ℝ) := by
      push_cast
      ring
    _ < W^3 := ht
    _ = W^(3-2/(n:ℝ)) * W^(2/(n:ℝ)) := by
      rw [← Real.rpow_add hw,sub_add_cancel]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_range hn he).2 (by positivity)

/-- For fixed n the logarithm may be taken at the actual height x+y. -/
theorem fixed_endpoint {n : ℕ} (hn : 0 < n) (α B : ℝ)
    (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ x y k : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Q x y = k^n ∧ N < x+y ∧
      B * Real.log ((x+y:ℕ):ℝ)^α * (radical (G x y):ℕ) < ((x+y:ℕ):ℝ)^(3-2/(n:ℝ)) := by
  obtain ⟨k,hk,h⟩ := simultaneous_endpoint α (B*(n:ℝ)^α) hα (by positivity) (N^2)
  obtain ⟨x,y,hx,hy,hxy,he,ht⟩ := h n hn
  have hw : N < x+y := by
    have := (basic x y).2
    rw [he] at this
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact lt_of_lt_of_le hk ((Nat.le_self_pow hn.ne' _).trans this)
  refine ⟨x,y,k,hx,hy,hxy,he,hw,lt_of_le_of_lt ?_ ht⟩
  have hq : x+y ≤ k^n := by
    rw [← he]
    unfold Q
    have hu := Nat.le_self_pow (by decide : 2 ≠ 0) x
    have hv := Nat.le_self_pow (by decide : 2 ≠ 0) y
    omega
  have hw' : (1:ℝ) ≤ ((x+y:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ x+y by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one hw')
    (show ((x+y:ℕ):ℝ) ≤ (k:ℝ)^n by exact_mod_cast hq)
  rw [Real.log_pow] at hl
  have hp := Real.rpow_le_rpow (Real.log_nonneg hw') hl hα
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.log_nonneg hk')] at hp
  rw [mul_assoc B ((n:ℝ)^α)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB.le) (Nat.cast_nonneg _)

end EisensteinPower

#print axioms EisensteinPower.balanced_transfer
#print axioms EisensteinPower.simultaneous_log_failure
#print axioms EisensteinPower.simultaneous_endpoint
#print axioms EisensteinPower.fixed_endpoint
