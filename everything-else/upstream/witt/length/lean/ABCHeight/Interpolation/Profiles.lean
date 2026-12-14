import ABCHeight.Interpolation.ChartDegree

/-! # The extremal high coefficient and its ordinary-degree spread -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

/-- Every ordinary degree lies between m and m+w. -/
def Spread (m w : ℕ) (P : MP K) :=
  ∀ e ∈ P.support, m ≤ ordinary e ∧ ordinary e ≤ m+w

lemma high_high (k : ℕ) (e : Exp) : high k (high k e) = high k e := by
  ext i
  simp [high, Finsupp.filter_apply]
  omega

lemma low_high (k : ℕ) (e : Exp) : low k (high k e) = 0 := by
  ext i
  simp [low, high, Finsupp.filter_apply]
  omega

lemma low_high_disjoint {k : ℕ} {a b : Exp}
    (ha : low k a = 0) (hb : b.support ⊆ range k) : Disjoint a.support b.support := by
  refine disjoint_left.mpr fun i hi hi' => Finsupp.mem_support_iff.mp hi ?_
  exact low_eq_zero.mp ha i (mem_range.mp (hb hi'))

/-- Maximize the number of high factors, then the ordinary degree
of a low monomial surviving in that coefficient. -/
lemma extreme {P : MP K} (hn : P ≠ 0) (k : ℕ) :
    ∃ a b : Exp, low k a = 0 ∧ Uses k (hasse a P) ∧
      b ∈ (hasse a P).support ∧ a ∈ (hasse b P).support ∧
      ∀ e ∈ (hasse a P).support, ordinary e ≤ ordinary b := by
  obtain ⟨d,hd,hmax⟩ :=
    exists_max_image P.support (fun e => ordinary (high k e)) (support_nonempty.mpr hn)
  have hlo := low_high k d
  have hs : Uses k (hasse (high k d) P) := by
    intro e he
    have hu := hmax _ (hasse_support he)
    rw [show high k (e + high k d) = high k e + high k (high k d)
           from Finsupp.filter_add, high_high, map_add] at hu
    exact high_eq_zero.mp (ordinary_zero (by omega))
  have hl : low k d ∈ (hasse (high k d) P).support := by
    rw [mem_support_iff, hasse_disjoint (low_disjoint_high k d), split_exp]
    exact mem_support_iff.mp hd
  obtain ⟨b,hb,hbmax⟩ := exists_max_image _ ordinary (show (hasse (high k d) P).support.Nonempty
    from ⟨_,hl⟩)
  refine ⟨high k d,b,hlo,hs,hb,?_,hbmax⟩
  rw [mem_support_iff, hasse_disjoint (low_high_disjoint hlo (hs _ hb)), add_comm]
  exact mem_support_iff.mp (hasse_support hb)

lemma spread_lift {P : MP K} {a b : Exp} {m w : ℕ}
    (hw : Spread m w P) (hmax : ∀ e ∈ (hasse a P).support, ordinary e ≤ ordinary b) :
    Spread (m-ordinary a) (ordinary a + ordinary b - m) (hasse a P) := by
  intro e he
  have hl := (hw _ (hasse_support he)).1
  have hu := hmax _ he
  rw [map_add] at hl
  omega

theorem cost_bound {r k p m w N : ℕ} {marks : Set K} {F : ℕ → MP K} {c : ℕ → K}
    {P : MP K} (h : Chart marks r k p N F c) (hkr : k ≤ r)
    (hs : Uses r P) (hw : Spread m w P)
    {a b : Exp} (ha : low k a = 0) (hne : a ∈ (hasse b P).support) :
    ∃ u : Exp, (p-1)*weight u + k*p*(ordinary a+ordinary b-m) ≤ k*p*w ∧
      aeval (powSums (r-k) c) (hasse u (hasse b P)) ≠ 0 := by
  have hs' : Uses r (hasse b P) := fun d hd =>
    (Finsupp.support_mono (show d ≤ d+b from le_self_add)).trans (hs _ (hasse_support hd))
  obtain ⟨u,hu,⟨e,he,hdeg⟩,heval⟩ := h.recover hkr hs' hne ha
  refine ⟨u,?_,heval⟩
  have hl := (hw _ (hasse_support hne)).1
  have hu' := (hw _ (hasse_support he)).2
  rw [map_add] at hl hu'
  have hg : (p-1)*ordinary u + p*(ordinary a+ordinary b-m) ≤ p*w := by
    have ha' := Nat.mul_le_mul_left p hu'
    have hb' : p * (ordinary a + ordinary b - m) + p*m =
        p * (ordinary a + ordinary b) := by rw [← mul_add, Nat.sub_add_cancel hl]
    rw [mul_add, mul_add] at ha'
    rw [mul_add p (ordinary a)] at hb'
    omega
  have h₁ := Nat.mul_le_mul_left (p-1) (weight_low hu)
  have h₂ := Nat.mul_le_mul_left k hg
  rw [mul_add, ← mul_assoc, ← mul_assoc k p, ← mul_assoc k p] at h₂
  rw [mul_left_comm] at h₁
  exact (Nat.add_le_add_right h₁ _).trans (by simpa only [mul_assoc] using h₂)

end ABCHeight.Interpolation
