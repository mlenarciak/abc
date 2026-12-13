module

public import FilSpec

/-!
The thin packet satisfies the same capped decoder estimates at every
prime p ≥ s, and the same line interpolation bounds at every prime.
The factorial change of central coordinate is undone only modulo p^s.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder

variable {s p : ℕ} [NeZero s] [Fact p.Prime] {a : ℝ} {q : ℕ}
    (P : Packet (G s ℤ) p) (d : ℤ)

def pull : Packet (Mask s) p where
  V := P.V
  B := P.B
  π := P.π
  F g := P.F (lift s d g)
  left_inv g := P.left_inv (lift s d g)

theorem pull_strong (h : P.FilStrong a q) : (pull P d).MaskStrong a q := by
  refine ⟨h.dim, h.pop, ?_⟩
  intro σ hσ hh hq
  obtain ⟨U,hu,hb,hline⟩ := h.line σ hσ hh hq
  refine ⟨fun m => U (lift s d m), fun _ => hu _, fun _ => hb _, ?_⟩
  intro g i t b
  simp only [pull, map_mul, lift_simple]
  exact hline _ _ (allowed_direction i d) t b

theorem pull_robust
    (hd : ((d * (s-1).factorial : ℤ) : Witt.W p s (ZMod p)) = 1)
    (h : P.CapRobust a q) : (pull P d).MaskRobust a q := by
  intro n σ L Alt Row Col instσ instRow instCol A z S first D degree radius β u
    hu₀ hu pol cert hD he hβ hr target mask
  let c : ℤ := d * (s-1).factorial
  let z' : L → σ → ℤ := fun i x => c * z i x
  have hc : (fun i x => (z' i x : Witt.W p s (ZMod p))) =
      fun i x => (z i x : Witt.W p s (ZMod p)) := by
    funext i x
    simp only [z', c, Int.cast_mul, hd, one_mul]
  have hsum (i : L) (j : Fin n) :
      ∑ x, A j x * z' i x = c * ∑ x, A j x * z i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  obtain ⟨dec,hdec⟩ := h (z:=z') (S:=S) (first:=first) (β:=β)
    (degree:=degree) (radius:=radius) hu₀ hu pol (by rw [hc]; exact cert) hD he hβ hr
    target (lift s d ∘ mask)
  refine ⟨dec, ?_⟩
  intro i T J hJ hT
  apply hdec i T J hJ
  intro j hj
  rw [hT j hj]
  simp only [pull, map_mul, lift_center, Function.comp_apply, hsum, c]

theorem packet_spec : MaskSpec := by
  intro s inst hs a ha ha' q hq
  obtain ⟨P,hP,hR⟩ := Fil.cappedDecoder s hs a ha ha' q hq
  have hc (p : ℕ) [Fact p.Prime] : ∃ d : ℤ,
      s ≤ p → ((d * (s-1).factorial : ℤ) : Witt.W p s (ZMod p)) = 1 := by
    by_cases h : s ≤ p
    · obtain ⟨d,hd⟩ := scale_exists p h
      exact ⟨d, fun _ => hd⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose d hd using hc
  exact ⟨fun p _ => pull (P p) (d p), fun p _ => pull_strong _ _ (hP p),
    fun p _ h => pull_robust _ _ (hd p h) (hR p)⟩

#print axioms packet_spec

end ABCHeight.Filiform
