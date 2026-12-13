module

public import ForkMenu

/-! Rotations of cube coordinates keep the menu test and rank-only property. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Cuts

open Matrix Finset Real NumberField

variable {K : Type} [Field K] {n : ℕ}

def rot (z : Cube n) : Cube n := (z.2.1,z.2.2,z.1)

def turn (P : Rule K) : Rule K := fun n T => P n (T ∘ rot)

lemma profile_rot (T : Cube n → K) :
    profile (T ∘ rot) = ((profile T).2.2,(profile T).1,(profile T).2.1) := by
  have h₁ : view₁ (T ∘ rot) = view₃ T := rfl
  have h₂ : view₂ (T ∘ rot) =
      (view₁ T).submatrix (Equiv.refl _) (Equiv.prodComm _ _) := rfl
  have h₃ : view₃ (T ∘ rot) =
      (view₂ T).submatrix (Equiv.refl _) (Equiv.prodComm _ _) := rfl
  simp only [profile,h₁,h₂,h₃,rank_submatrix]

variable {P : Rule K} {C : ℝ}

lemma RankOnly.turn (h : RankOnly P) : RankOnly (Cuts.turn P) := by
  intro n _ T U he
  apply h
  rw [profile_rot,profile_rot,he]

lemma CubeMenu.turn [NumberField K] (h : CubeMenu P C) : CubeMenu (Cuts.turn P) C := by
  intro n _ T b p g hb hl hg hm hu hv
  apply h n (T ∘ rot) b p g hb hl hg hm
  · exact fun v z => hu v (rot z)
  · intro v
    obtain ⟨Y,hY,he⟩ := hv v
    exact ⟨Y ∘ rot,hY,fun z => he (rot z)⟩

lemma turn_ghz : turn P n ghz = P n ghz := by
  have ht : (ghz : Cube n → K) ∘ rot = ghz := by
    funext z
    simp only [Function.comp_apply,ghz,rot]
    congr 1
    exact propext ⟨fun h => ⟨(h.1.trans h.2).symm,h.1⟩,fun h => ⟨h.2,(h.1.trans h.2).symm⟩⟩
  rw [turn,ht]

variable [NeZero n]

def third (z : Cube n) : K := if z.2.2=0 ∧ z.1=z.2.1 then 1 else 0

lemma turn_left : turn P n (fork 1 0) = P n (fork 0 1) := by
  have h : (fork 1 0 : Cube n → K) ∘ rot = fork 0 1 := by
    funext z
    rw [Function.comp_apply,fork,fork,ite_self,ite_self,zero_add,add_zero]
    dsimp [rot]
    congr 1
    exact propext (and_congr_right fun _ => eq_comm)
  rw [turn,h]

lemma turn_right : turn P n (fork 0 1) = P n third := by
  have h : (fork 0 1 : Cube n → K) ∘ rot = third := by
    funext z
    rw [Function.comp_apply,fork,third,ite_self,zero_add]
    dsimp [rot]
    congr 1
    exact propext (and_congr_right fun _ => eq_comm)
  rw [turn,h]

lemma turn_third : turn P n third = P n (fork 1 0) := by
  have h : (third : Cube n → K) ∘ rot = fork 1 0 := by
    funext z
    simp [rot,fork,third]
    rfl
  rw [turn,h]

/-- At least two of the three wires must be as expensive as the shared label
at the level of log-slopes, even allowing bounded calibration errors. -/
theorem no_three_wire_menu [NumberField K] {a b c w D : ℝ} (hP : RankOnly P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ D)
    (hw : max a b < w ∨ max b c < w ∨ max c a < w)
    (h₀ : ∀ n [NeZero n], P n 0 ≤ 0)
    (hl : ∀ n [NeZero n], P n (fork 1 0) ≤ ↑(a*log n+D))
    (hr : ∀ n [NeZero n], P n (fork 0 1) ≤ ↑(b*log n+D))
    (ht : ∀ n [NeZero n], P n third ≤ ↑(c*log n+D))
    (hg : ∀ n [NeZero n], ↑(w*log n-D) ≤ P n ghz) :
    ¬ CubeMenu P C := by
  intro menu
  rcases hw with h|h|h
  · exact no_profile_menu_bounded hP ha hb h hd h₀ hl hr hg menu
  · refine no_profile_menu_bounded hP.turn hb hc h hd h₀ ?_ ?_ ?_ menu.turn <;> intro i _
    · rw [turn_left]; exact hr i
    · rw [turn_right]; exact ht i
    · rw [turn_ghz]; exact hg i
  · refine no_profile_menu_bounded hP.turn.turn hc ha h hd h₀ ?_ ?_ ?_ menu.turn.turn <;> intro i _
    · rw [turn_left,turn_right]; exact ht i
    · rw [turn_right,turn_third]; exact hl i
    · rw [turn_ghz,turn_ghz]; exact hg i

#print axioms no_three_wire_menu
end ABCHeight.Cuts
