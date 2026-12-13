module
public import MixedDual

/-! A triangular perturbation keeps the potential criterion. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed

open MvPolynomial
variable {I J K : Type} [Field K] {safe : Mon I → Prop}
    {w e : I → ℕ} {W H : J → ℕ} {L E : J → Poly I K} {D : ℕ}

def Floor (e : I → ℕ) (a T : ℕ) (v : Vec I K) : Prop :=
  ∀ m, v m ≠ 0 → T ≤ wt e m + a

def part (e : I → ℕ) (a T : ℕ) (v : Vec I K) : Vec I K :=
  fun m => if wt e m + a = T then v m else 0

theorem part_nonzero {a T : ℕ} {v : Vec I K} {m : Mon I} (hm : part e a T v m ≠ 0) :
    wt e m + a = T ∧ v m ≠ 0 := by
  by_cases h : wt e m + a = T
  · exact ⟨h,by simpa [part,h] using hm⟩
  · exact False.elim (hm (ite_eq_right h))

theorem Layer.part {a d : ℕ} {v : Vec I K} (h : Layer safe w a d v) (e : I → ℕ) (b T : ℕ) :
    Layer safe w a d (Mixed.part e b T v) :=
  fun m hm => h m (part_nonzero hm).2

theorem top_action {A B : Poly I K} {a b T : ℕ} {v : Vec I K}
    (hA : IsWeightedHomogeneous e A a)
    (hB : ∀ m ∈ (B - A).support, wt e m < a)
    (hv : Floor e b T v) :
    act A (part e b T v) = part e (a+b) T (act B v) := by
  funext m
  by_cases hm : wt e m + (a+b) = T
  · have hsmall : act (B - A) v m = 0 := by
      by_contra hn
      obtain ⟨n,h1,h2⟩ := act_source hn
      have hh := hv _ h2
      have := hB n h1
      rw [map_add] at hh
      omega
    rw [act_subPoly, Pi.sub_apply, sub_eq_zero] at hsmall
    rw [show part e (a+b) T (act B v) m = _ from ite_eq_left hm, hsmall, act_sum, act_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have he : wt e n = a := hA (mem_support_iff.mp hn)
    rw [show part e b T v (m+n) = v (m+n) from ite_eq_left (by rw [map_add, he, add_assoc, hm])]
  · rw [show part e (a+b) T (act B v) m = 0 from ite_eq_right hm]
    by_contra hn
    obtain ⟨n,h1,h2⟩ := act_source hn
    have hh := (part_nonzero h2).1
    have he : wt e n = a := hA (mem_support_iff.mp h1)
    rw [map_add, he, add_assoc] at hh
    exact hm hh

theorem perturb (hs : Lower safe) (hd : ∀ a, IsWeightedHomogeneous w (E a) (W a))
    (hL : ∀ a, IsWeightedHomogeneous e (L a) (H a))
    (hE : ∀ a m, m ∈ (E a - L a).support → wt e m < H a)
    (R : ℕ) (hR : ∀ m a, wt w m + W a ≤ D → wt e m + H a ≤ R)
    (h : Potentials safe w W L D) : Potentials safe w W E D := by
  have build (r T : ℕ) (hr : r + T > R) (d : ℕ) (hd' : d ≤ D) (y : J → Vec I K)
      (hy : ∀ a, Layer safe w (W a) d (y a)) (hc : CurlFree E y)
      (hT : ∀ a, Floor e (H a) T (y a)) :
      ∃ v, Layer safe w 0 d v ∧ ∀ a, act (E a) v = y a := by
    induction r generalizing T y with
    | zero =>
      refine ⟨0, Layer.zero, ?_⟩
      intro a
      rw [act_zero]
      funext m
      by_contra hn
      have hn' : y a m ≠ 0 := Ne.symm hn
      have ht := hT a m hn'
      have := hR m a ((hy a m hn').2.trans_le hd')
      omega
    | succ r ih =>
      let y₀ (a : J) := part e (H a) T (y a)
      have hcy : CurlFree L y₀ := by
        intro a b
        unfold y₀
        rw [top_action (hL a) (hE a) (hT b), top_action (hL b) (hE b) (hT a),
          hc a b, add_comm (H a)]
      obtain ⟨v,hv,hv'⟩ := h d hd' y₀ (fun a => (hy a).part e (H a) T) hcy
      let v₀ := part e 0 T v
      have hv₀ : Layer safe w 0 d v₀ := hv.part e 0 T
      have hvT : Floor e 0 T v₀ := fun _ hne => (part_nonzero hne).1.ge
      let z (a : J) := y a - act (E a) v₀
      have hz (a : J) : Layer safe w (W a) d (z a) :=
        (hy a).sub (by simpa only [add_zero] using hv₀.act hs (hd a))
      have hcz : CurlFree E z := by
        intro a b
        unfold z
        rw [act_sub, act_sub, hc a b, act_comm]
      have ht (a : J) : Floor e (H a) (T+1) (z a) := by
        intro n hn
        by_contra! hlt
        have htf : act (E a - L a) v₀ n = 0 := by
          by_contra hne
          obtain ⟨m,hm,hvm⟩ := act_source hne
          have hsmall := hE a m hm
          have hwt := hvT _ hvm
          rw [map_add] at hwt
          omega
        rw [act_subPoly, Pi.sub_apply, sub_eq_zero] at htf
        apply hn
        have hvl : act (L a) v₀ n = y a n := by
          by_cases hll : wt e n + H a = T
          · rw [act_sum, ← show act (L a) v n = y a n by
                             rw [hv' a]; exact ite_eq_left hll, act_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have he : wt e m = H a := hL a (mem_support_iff.mp hm)
            rw [show v₀ (n+m) = v (n+m) from ite_eq_left (by rw [map_add, he, add_zero, hll])]
          · have hy' : y a n = 0 := by
              by_contra hne
              have := hT a n hne
              omega
            rw [hy']
            by_contra hne
            obtain ⟨m,hm,hvm⟩ := act_source hne
            have he : wt e m = H a := hL a (mem_support_iff.mp hm)
            have hwt := hvT _ hvm
            rw [map_add, he] at hwt
            omega
        simp only [z, Pi.sub_apply, htf, hvl, sub_self]
      obtain ⟨u,hu,hu'⟩ := ih (T+1) (by omega) z hz hcz ht
      refine ⟨u + v₀, hu.add hv₀, ?_⟩
      intro a
      rw [act_add, hu' a]
      exact sub_add_cancel ..
  intro d hd' y hy hc
  exact build (R+1) 0 (by omega) d hd' y hy hc (fun _ _ _ => Nat.zero_le _)

end ABCHeight.Mixed
