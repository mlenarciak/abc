import Mathlib.Tactic

/-!
Prime-by-prime accounting for a product divided by a least common multiple.
The functions below stand for valuation columns at a single prime.
-/

namespace OverlapMass

variable {ι : Type*} (s : Finset ι)

def overlap (v : ι → ℕ) := (∑ i ∈ s, v i) - s.sup v

theorem monotone {u v : ι → ℕ} (h : ∀ i ∈ s, u i ≤ v i) :
    overlap s u ≤ overlap s v := by
  let w := fun i => v i - u i
  have ht : (∑ i ∈ s, v i) = (∑ i ∈ s, u i) + ∑ i ∈ s, w i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact (Nat.add_sub_of_le (h i hi)).symm
  have hm : s.sup v ≤ s.sup u + ∑ i ∈ s, w i := by
    apply Finset.sup_le
    intro i hi
    calc
      _ = u i + w i := (Nat.add_sub_of_le (h i hi)).symm
      _ ≤ _ := Nat.add_le_add (Finset.le_sup (f:=u) hi)
        (Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hi)
  unfold overlap
  omega

/-- g marks a single copy of a prime in each selected nonbasis row.
A supporting basis row has g=0 and positive valuation. -/
theorem projection {g v : ι → ℕ} (h : ∀ i ∈ s, g i ≤ v i)
    (h1 : ∀ i ∈ s, g i ≤ 1)
    (hs : ∀ i ∈ s, 0 < g i → ∃ j ∈ s, g j = 0 ∧ 0 < v j) :
    ∑ i ∈ s, g i ≤ overlap s v := by
  classical
  let w := fun i => v i - g i
  have ht : (∑ i ∈ s, v i) = (∑ i ∈ s, g i) + ∑ i ∈ s, w i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact (Nat.add_sub_of_le (h i hi)).symm
  have hm : s.sup v ≤ ∑ i ∈ s, w i := by
    apply Finset.sup_le
    intro i hi
    by_cases hz : g i = 0
    · simpa only [w,hz,Nat.sub_zero] using
        (Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hi)
    obtain ⟨j,hj,hgj,hvj⟩ := hs i hi (by omega)
    have hne : i ≠ j := by intro e; exact hz (e.symm ▸ hgj)
    have hsub : ({i,j} : Finset ι) ⊆ s := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl <;> assumption
    have hb : ∑ l ∈ ({i,j} : Finset ι), w l ≤ ∑ l ∈ s, w l :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hne] at hb
    have := h1 i hi
    have he : w i + w j = v i - g i + v j := by simp [w,hgj]
    omega
  unfold overlap
  omega

/-- Pair the two signs on a positive shell, leaving a factor 2 to pay
for the numerators on the axes. -/
theorem signed_pairs {a b x y : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b)
    (hx : x ≤ a*b+1) (hy : y ≤ a+b) :
    2*(x*y) ≤ (a*b)^2 := by
  have hh : 4*(a+b) ≤ a*b := by nlinarith
  have hw : a*b+1 ≤ 2*(a*b) := by nlinarith
  calc
    _ ≤ 2*(2*(a*b)*(a+b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (hx.trans hw) hy)
    _ = (a*b)*(4*(a+b)) := by ring
    _ ≤ (a*b)*(a*b) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

/-- The arithmetic weight of the shells, with the index shifted by one. -/
theorem shells (H : ℕ) :
    (∑ j ∈ Finset.range H.sqrt, (j+1)^2 * (H/(j+1)^2)) ≤ H*H.sqrt := by
  calc
    _ ≤ ∑ _j ∈ Finset.range H.sqrt, H :=
      Finset.sum_le_sum (fun j _ => Nat.mul_div_le H ((j+1)^2))
    _ = _ := by simp [Nat.mul_comm]

/-- Uniform interpolation of the total and pairwise estimates. -/
theorem sparse_mean {M t G J : ℝ} (ht : 0 < t) (hG : 0 ≤ G)
    (hM : 0 ≤ M) (h1 : M ≤ t^2*G) (h2 : M ≤ J) :
    (M/t)^2 ≤ G*J := by
  rw [div_pow,div_le_iff₀ (by positivity)]
  have h := mul_le_mul h1 h2 hM (by positivity)
  linarith

#print axioms monotone
#print axioms projection
#print axioms signed_pairs
#print axioms shells
#print axioms sparse_mean

end OverlapMass
