import ABCHeight.Descent.Station
import DiagonalCaps

/-!
# Iterated finite descent

The estimate holds for every sequence of mixtures at the prescribed
caps. The boundary cases r = 0,1 are included in the argument.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

variable {F : Type*} [Field F] {s : Finset F} {D : F → ℝ} {r : ℕ}

noncomputable def chain (hz : 0 ∈ s) (U : Station s D r 0) : ∀ i, Station s D r i
  | 0 => U
  | i+1 => (Station.exists_next hz (chain hz U i)).choose

lemma chain_step (hz : 0 ∈ s) (U : Station s D r 0) (i : ℕ) :
    Progress (chain hz U i) (chain hz U (i+1)) := by
  rw [chain]
  exact (Station.exists_next hz (chain hz U i)).choose_spec

lemma Station.terminal (hz : 0 ∈ s) (U : Station s D r (r/2)) :
    mass U.P = 0 ∧ U.L ≤ D 0 - U.S ∧ U.S ≤ D 0 := by
  have hh (i : ℕ) : r < powers (r/2) i := by unfold powers; omega
  have ht := closed_cost U.nonzero U.energy U.range hh (U.tags _ hz)
  exact ⟨closed_mass U.nonzero U.range hh,ht.1,sub_nonneg.mp ht.2⟩

theorem iterated {P : ZP ℕ F} {L h : ℝ} (hz : 0 ∈ s) (hn : P ≠ 0)
    (he : Energy (2+·) L P) (hs : Strong (mass P) P)
    (hr : InRange (2+·) ((r:ℝ)+2) P)
    (ht : ∀ c ∈ s, Tag (mass P) (D c) (translate (2+·) c P))
    (hh : 0 ≤ h) {Z v : ℕ → ℝ}
    (hm : ∀ i < r / 2, LabelMixture s D (cap r h i) (Z i) (v i)) :
    L ≤ h*mass P + running Z (r/2) + D 0 * multiplier r h v (r/2) := by
  let U : Station s D r 0 := ⟨P,L,0,hn,by rwa [powers_zero],hs,by rwa [powers_zero],
    fun c hc => by rw [powers_zero,sub_zero]; exact ht c hc⟩
  let T := chain hz U
  let S (i : ℕ) := (T i).S
  let E (i : ℕ) := (T i).L
  let M (i : ℕ) : ℝ := mass (T i).P
  let μ (i : ℕ) : ℝ := width (powers i) (T i).P
  have hp (i : ℕ) : Progress (T i) (T (i+1)) := chain_step hz U i
  obtain ⟨h0,hL,hD⟩ := Station.terminal hz (T (r/2))
  have hsteps : Steps r h (D 0) (r/2) Z v S E M := by
    refine steps_of_caps (μ:=μ) (by positivity) hh ?_ ?_ hL hD
      (fun i hi => (hm i hi).unit) (fun i _ => (hp i).1) ?_ ?_
    · simp [S,T,chain,U]
    · simp [M,h0]
    · intro i _
      refine ⟨Nat.cast_nonneg _,le_sub_iff_add_le'.mpr ?_⟩
      dsimp only [M,μ]
      exact_mod_cast (hp i).2.1
    intro i hi
    exact (hp i).2.2 _ _ _ (hm i hi)
  simpa only [E,M,T,U,chain] using hsteps.sum

theorem Admissible.iterate {P : ZP ℕ F} {L h : ℝ}
    (q : Admissible s D r L P) (hz : 0 ∈ s) (hh : 0 ≤ h)
    {Z v : ℕ → ℝ} (hm : ∀ i < r / 2, LabelMixture s D (cap r h i) (Z i) (v i)) :
    L ≤ h*mass P + running Z (r/2) + D 0 * multiplier r h v (r/2) :=
  iterated hz q.nonzero q.energy q.strong q.range q.tags hh hm

end ABCHeight.Descent.Tangent
