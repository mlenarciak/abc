module

public import PriceCuts

/-! Exact flattening profiles for a shared label and a two-arm example. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Cuts

open Matrix Finset

variable {K : Type} [Field K] {n : ℕ}

def profile (T : Cube n → K) : ℕ × ℕ × ℕ :=
  ((view₁ T).rank,(view₂ T).rank,(view₃ T).rank)

def ghz (z : Cube n) : K := if z.1=z.2.1 ∧ z.2.1=z.2.2 then 1 else 0

lemma profile_ghz : profile (ghz : Cube n → K) = (n,n,n) := by
  have h₁ : (view₁ (ghz : Cube n → K)).rank = n := by
    apply full (fun j => (j,j))
    · intro i; simp [view₁,ghz]
    · intro i j h; simp [view₁,ghz,h]
  have h₂ : (view₂ (ghz : Cube n → K)).rank = n := by
    apply full (fun i => (i,i))
    · intro i; simp [view₂,ghz]
    · intro i j h; simp [view₂,ghz,h]
  have h₃ : (view₃ (ghz : Cube n → K)).rank = n := by
    apply full (fun i => (i,i))
    · intro i; simp [view₃,ghz]
    · intro i j h; simp [view₃,ghz,Ne.symm h]
  rw [profile,h₁,h₂,h₃]

lemma profile_zero : profile (0 : Cube n → K) = (0,0,0) := by
  have h₁ : view₁ (0 : Cube n → K) = 0 := rfl
  have h₂ : view₂ (0 : Cube n → K) = 0 := rfl
  have h₃ : view₃ (0 : Cube n → K) = 0 := rfl
  simp [profile,h₁,h₂,h₃]

variable [NeZero n] {x y : K}

private lemma full₁ (hy : y ≠ 0) (hz : x+y ≠ 0) :
  (view₁ (fork x y : Cube n → K)).rank = n := by
  apply full (fun j => (0,j))
  · intro i
    by_cases h : i=0 <;> simp [view₁,fork,h,hz,hy]
  · intro i j h
    by_cases h' : i=0
    · subst i
      simp [view₁,fork,h]
    · simp [view₁,fork,h,h']

private lemma full₂ (hx : x ≠ 0) (hz : x+y ≠ 0) :
  (view₂ (fork x y : Cube n → K)).rank = n := by
  apply full (fun i => (0,i))
  · intro i
    by_cases h : i=0 <;> simp [view₂,fork,h,hz,hx]
  · intro i j h
    by_cases h' : i=0
    · subst i
      simp [view₂,fork,h]
    · simp [view₂,fork,h,h']

private lemma full₃ (hx : x ≠ 0) (hz : x+y ≠ 0) :
  (view₃ (fork x y : Cube n → K)).rank = n := by
  apply full (fun j => (0,j))
  · intro i
    by_cases h : i=0 <;> simp [view₃,fork,h,hz,hx]
  · intro i j h
    by_cases h' : j=0
    · subst j
      simp [view₃,fork,Ne.symm h]
    · simp [view₃,fork,Ne.symm h,h']

lemma profile_both (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0) :
    profile (fork x y : Cube n → K) = (n,n,n) := by
  rw [profile,full₁ hy hz,full₂ hx hz,full₃ hx hz]

private lemma nonzero_rank (M : Matrix (Fin n) (Fin n × Fin n) K)
    (h : M 0 (0,0) ≠ 0) : 1 ≤ M.rank := by
  apply (M.le_rank_iff_minor 1).mpr
  refine ⟨fun _ => 0,fun _ => (0,0),?_⟩
  rw [det_unique]
  exact h

lemma profile_left (hx : x ≠ 0) :
    profile (fork x 0 : Cube n → K) = (1,n,n) := by
  have h₁ : (view₁ (fork x 0 : Cube n → K)).rank = 1 := by
    refine le_antisymm ?_ (nonzero_rank _ (by simp [view₁,fork,hx]))
    rw [← card_singleton (0:Fin n)]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have hh : i ≠ 0 := by simpa using hi
    ext j
    simp [view₁,Matrix.row,fork,hh]
  rw [profile,h₁,full₂ hx (by rwa [add_zero]),full₃ hx (by rwa [add_zero])]

lemma profile_right (hy : y ≠ 0) :
    profile (fork 0 y : Cube n → K) = (n,1,n) := by
  have h₂ : (view₂ (fork 0 y : Cube n → K)).rank = 1 := by
    refine le_antisymm ?_ (nonzero_rank _ (by simp [view₂,fork,hy]))
    rw [← card_singleton (0:Fin n)]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have hh : i ≠ 0 := by simpa using hi
    ext j
    simp [view₂,Matrix.row,fork,hh]
  have h₃ : (view₃ (fork 0 y : Cube n → K)).rank = n := by
    apply full (fun i => (i,0))
    · intro i; simp [view₃,fork,hy]
    · intro i j h; simp [view₃,fork,Ne.symm h]
  rw [profile,full₁ hy (by rwa [zero_add]),h₂,h₃]

#print axioms profile_both
#print axioms profile_ghz
end ABCHeight.Cuts
