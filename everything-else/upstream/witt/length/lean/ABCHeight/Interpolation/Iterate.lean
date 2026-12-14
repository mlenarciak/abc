import ABCHeight.Interpolation.Profiles

/-!
# The cost of the missing coordinates

Each length r has k = floor(r/base) missing coordinates. For the
characteristic-p power-sum application, base is p raised to the
dimension of the span of the allowed shifts over the prime field.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

/-- Every length up to R admits a chart for the same set of marks. -/
def Charts (marks : Set K) (p base R : ℕ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ R → ∃ N F c, Chart marks r (r/base) p N F c

/-- Finite form of the sum of floors, padded with zeros when r < base^t. -/
def floors (base t r : ℕ) := ∑ i ∈ range t, r / base ^ i

lemma floors_succ (base t r : ℕ) :
    floors base (t+1) r = r + floors base t (r/base) := by
  rw [floors, floors, sum_range_succ', pow_zero, Nat.div_one, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]

private lemma combine_cost {r k p L D₀ D₁ a b u w w' z : ℕ}
    (hkr : k ≤ r)
    (hu : (p-1)*u + k*p*w' ≤ k*p*w)
    (hv : L - b - u ≤ r*D₀ + (r-k)*D₁)
    (hb : (p-1)*b ≤ (p-1)*(k*D₁ + z*D₀) + k*p*w')
    (ha : a = r+z) :
    (p-1)*L ≤ (p-1)*(r*D₁ + a*D₀) + k*p*w := by
  subst a
  have hh : L ≤ r*D₀ + (r-k)*D₁ + b + u := by omega
  have hmult := Nat.mul_le_mul_left (p-1) hh
  have he : (r-k)*D₁ + k*D₁ = r*D₁ := by rw [← add_mul, Nat.sub_add_cancel hkr]
  have he' : (p-1)*(r*D₁ + (r+z)*D₀) = (p-1)*(r*D₀ + (r-k)*D₁) +
      (p-1)*(k*D₁ + z*D₀) := by
    rw [← mul_add, add_mul r z]
    congr 1
    omega
  rw [he']
  rw [mul_add _ _ u, mul_add _ _ b] at hmult
  omega

/-- The nonuniform rank bound with a width term, conditional on
power-sum charts alone. -/
theorem chart_iteration {p base R : ℕ} {marks : Set K}
    (hch : Charts marks p base R) (hbase : 2 ≤ base)
    {r t L D₀ D₁ m w : ℕ} {P : MP K}
    (hr : 1 ≤ r) (hR : r ≤ R) (ht : r < base^t)
    (hn : P ≠ 0) (h : Bounded r L D₀ D₁ marks P) (hw : Spread m w P) :
    (p-1)*L ≤ (p-1)*(r*D₁ + floors base t r*D₀) + (r/base)*p*w := by
  induction t generalizing r L m w P with
  | zero =>
    rw [pow_zero] at ht
    omega
  | succ t ih =>
    let k := r/base
    have hkr : k ≤ r := Nat.div_le_self _ _
    obtain ⟨N,F,c,hc⟩ := hch r hr hR
    obtain ⟨a,b,ha,hs,hb,hab,hmax⟩ := extreme hn k
    obtain ⟨u,hcost,hev⟩ := cost_bound hc hkr h.uses hw ha hab
    have hres := ((h.lift b).lift u).residue hr hc.admissible hev
    refine combine_cost hkr hcost hres ?_ (floors_succ _ _ _)
    by_cases hk : k = 0
    · have h0 := weight_low (hs b hb)
      rw [hk, zero_mul] at h0
      rw [Nat.eq_zero_of_le_zero h0, mul_zero]
      exact Nat.zero_le _
    have ht' : k < base ^ t := by
      rw [pow_succ] at ht
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < base)).mpr ht
    have hh := ih (Nat.pos_of_ne_zero hk) (hkr.trans hR) ht'
      (support_nonempty.mp ⟨b,hb⟩) ((h.lift a).shrink hs) (spread_lift hw hmax)
    have hbu := (h.lift a).upper b hb
    exact (Nat.mul_le_mul_left (p-1) hbu).trans (hh.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p
        (Nat.div_le_self k base))) _))

theorem chart_degree {p base R : ℕ} {marks : Set K}
    (hch : Charts marks p base R) (hbase : 2 ≤ base)
    (P : BPoly K) {r t L D₀ D₁ m w : ℕ}
    (hr : 1 ≤ r) (hR : r ≤ R) (ht : r < base^t)
    (hn : P ≠ 0) (hs : bUses r P) (hh : IsWeightedHomogeneous bWeight P L)
    (hb : degreeOf none P ≤ D₀)
    (hd : ∀ c ∈ marks, degreeOf none (aeval (bMark c) P) ≤ D₁)
    (hw : ∀ d ∈ P.support, m ≤ ordinary d.some ∧ ordinary d.some ≤ m+w) :
    (p-1)*L ≤ (p-1)*(r*D₁ + floors base t r*D₀) + (r/base)*p*w := by
  have h : Bounded r L D₀ D₁ marks (atOne P) :=
    ⟨atOne_uses hs, fun _ he => (atOne_band hh hb he).1,
      fun _ he => (atOne_band hh hb he).2,
      fun c hc _ he => mark_band P _ hh (hd c hc) he⟩
  refine chart_iteration (m:=m) hch hbase hr hR ht (atOne_ne hn hh) h ?_
  intro e he
  obtain ⟨d,hde,rfl⟩ := atOne_support he
  exact hw d hde

end ABCHeight.Interpolation
