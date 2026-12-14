import ABCHeight.Interpolation.Jet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted interpolation on partitions

For a sparse polynomial with nonincreasing exponent tuples of length k,
the first nonzero Taylor coefficient at one has weight at most
((r+k-1)U-kH-k(k-1)m)/r under the support restrictions in Shape.
Here m is any common lower bound on all exponents. Retaining m in the
induction replaces division by a common monomial.
-/

noncomputable section
namespace ABCHeight.Interpolation

open Finset
open scoped Classical

structure Shape (k r U H m : ℕ) (x : Tuple) : Prop where
  stop : Stops k x
  mono : Antitone x
  floor : ∀ i < k, m ≤ x i
  upper : size k x ≤ U
  lower : ∀ i, i+1 = k → H ≤ size k x + (r-k) * x i

private theorem projected {K : Type*} [CommRing K] {k r U H m : ℕ}
    (s : Finset Tuple) (c : Tuple → K) (b : ℕ)
    (hs : ∀ x ∈ s, Shape (k+1) r U H m x)
    (prev : ∀ j < b, ∀ y ∈ s.image (cut k), part k s c j y = 0)
    (y : Tuple) (hy : y ∈ surviving k s c b) :
    Stops k y ∧ Antitone y ∧ ∃ a : ℕ, m ≤ a ∧ size k y + a + b ≤ U ∧
      H ≤ size k y + (r-(k+1)+1) * a ∧ ∀ i < k, a+b ≤ y i := by
  obtain ⟨him, hne⟩ := mem_filter.mp hy
  obtain ⟨x₀, hx₀, he₀⟩ := mem_image.mp him
  have hn : (fiber k s y).Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, he₀⟩⟩
  obtain ⟨x, hx, hmin⟩ := (fiber k s y).exists_min_image (fun z => z k) hn
  obtain ⟨x', hx', hspan⟩ :=
    moment_width (fiber k s y) c (fun z => z k) b (x k) hmin hne
      (fun j hj => prev j hj y him)
  obtain ⟨hxs, he⟩ := mem_filter.mp hx
  obtain ⟨hx's, he'⟩ := mem_filter.mp hx'
  have sh := hs x hxs
  have sh' := hs x' hx's
  have hstop : Stops k y := by
    intro i hi
    rw [← he, cut, ite_eq_right (not_lt.mpr hi)]
  have heq (i : ℕ) (hi : i < k) : y i = x i := by
    rw [← he, cut, ite_eq_left hi]
  have hmono : Antitone y := by
    intro i j hij
    by_cases hj : j < k
    · rw [heq i (lt_of_le_of_lt hij hj), heq j hj]
      exact sh.mono hij
    · exact (hstop j (le_of_not_gt hj)).trans_le (Nat.zero_le _)
  refine ⟨hstop, hmono, x k, sh.floor k (by omega), ?_, ?_, ?_⟩
  · have h := sh'.upper
    unfold size at h
    rw [sum_range_succ] at h
    rw [← he', cut_size]
    rw [add_assoc]
    exact (Nat.add_le_add_left hspan _).trans h
  · have h := sh.lower k rfl
    unfold size at h
    rw [sum_range_succ] at h
    rw [← he, cut_size, add_mul, one_mul]
    unfold size
    omega
  · intro i hi
    rw [← he', cut, ite_eq_left hi]
    exact hspan.trans (sh'.mono hi.le)

private theorem budget {k r U H m b T u : ℕ} (hr : k+1 ≤ r)
    (hgo : T + k*(H+(r-(k+1)+1)*b) + k*(k-1)*(m+b) ≤ (r+k-1)*u)
    (hub : u+m+b ≤ U)
    (hlo : (r-(k+1))*u + H + (r-(k+1)+1)*b ≤ (r-(k+1)+1)*U) :
    T + r*((k+1)*b) + (k+1)*H + (k+1)*k*m ≤ (r+k)*U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show k+1+t+k-1 = 2*k+t by omega, Nat.add_sub_cancel_left] at hgo
  rw [Nat.add_sub_cancel_left] at hlo
  have hk : k*(k-1)*(m+b) + k*(m+b) = k*k*(m+b) := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one]; ring
  linarith only [hgo, hlo, Nat.mul_le_mul_left (2*k) hub, hk]

private theorem eliminate {K : Type*} [CommRing K] {k r U H m : ℕ}
    (s : Finset Tuple) (c : Tuple → K) (b : ℕ)
    (hs : ∀ x ∈ s, Shape (k+1) r U H m x)
    (prev : ∀ j < b, ∀ y ∈ s.image (cut k), part k s c j y = 0)
    (hn : (surviving k s c b).Nonempty) (hr : k+1 ≤ r) :
    ∃ u, u+m+b ≤ U ∧
      (r-(k+1))*u + H + (r-(k+1)+1)*b ≤ (r-(k+1)+1)*U ∧
      ∀ y ∈ surviving k s c b, Shape k r u (H+(r-(k+1)+1)*b) (m+b) y := by
  obtain ⟨w, hw, hmax⟩ := (surviving k s c b).exists_max_image (size k) hn
  obtain ⟨_, _, a, ha, hu, hl, _⟩ := projected s c b hs prev w hw
  refine ⟨size k w, by omega, ?_, ?_⟩
  · linarith only [hl, Nat.mul_le_mul_left (r-(k+1)+1) hu]
  · intro y hy
    obtain ⟨hstop, hmono, a', ha', _, hl', hfloor⟩ := projected s c b hs prev y hy
    refine ⟨hstop, hmono, fun i hi => by have := hfloor i hi; omega, hmax y hy, ?_⟩
    intro i hi
    have h := Nat.mul_le_mul_left (r-(k+1)+1) (hfloor i (by omega))
    rw [mul_add] at h
    rw [show r-k = r-(k+1)+1 by omega]
    exact (Nat.add_le_add_right hl' _).trans (by
      rw [add_assoc]
      exact Nat.add_le_add_left h _)

/-- Weighted order at the all-ones vector for a nonzero polynomial
with partition support, in arbitrary characteristic. -/
theorem partition_interpolation {K : Type*} [CommRing K] {k r U H m : ℕ}
    (s : Finset Tuple) (c : Tuple → K)
    (hk : k ≤ r) (hn : s.Nonempty) (hc : ∀ x ∈ s, c x ≠ 0)
    (hs : ∀ x ∈ s, Shape k r U H m x) :
    ∃ d : Tuple, Stops k d ∧ jet k s c d ≠ 0 ∧
       r * wt k d + k*H + k*(k-1)*m ≤ (r+k-1)*U := by
  induction k generalizing s c U H m with
  | zero =>
    obtain ⟨x, hx⟩ := hn
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_, by simp [wt]⟩
    unfold jet
    rw [sum_eq_single_of_mem x hx]
    · simpa using hc x hx
    · intro y hy hne
      exact False.elim (hne (funext fun i =>
        ((hs y hy).stop i (Nat.zero_le _)).trans ((hs x hx).stop i (Nat.zero_le _)).symm))
  | succ k ih =>
    obtain ⟨b, hb, hp⟩ := first_part k s c hn hc (fun x hx => (hs x hx).stop)
    obtain ⟨u, hub, hlo, hsh⟩ := eliminate s c b hs hp hb hk
    obtain ⟨d, hd, he, hj⟩ := ih (surviving k s c b) (part k s c b)
      (by omega) hb (fun _ hx => (mem_filter.mp hx).2) hsh
    refine ⟨put k d b, put_stops hd b, ?_, ?_⟩
    · rw [jet_put]
      exact he
    · rw [put_weight, mul_add, Nat.succ_sub_one, show r+k.succ-1 = r+k by omega]
      exact budget hk hj hub hlo

end ABCHeight.Interpolation
