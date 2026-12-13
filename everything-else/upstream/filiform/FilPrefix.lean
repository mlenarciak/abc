module

public import FilDigit
public import FilMatch

/-!
Cost of complete words for integral masks, and uniform bounds for every
prefix. The latter use that the scalar projection is additive.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real
open scoped Pointwise
open OAI.NumberTheory.ABC.Transport.BoxAux (budget_length ceil_exp_le)
open OAI.NumberTheory.ABC.Transport (wordLength)

variable {s : ℕ} [NeZero s] {Y : ℝ}

def alphabet (s : ℕ) [NeZero s] (Y : ℝ) :=
  letters s 1 (Y+maxDigit s) (Y+1)

theorem Box.word (x : Box s Y) (hy : 0 ≤ Y) : x.val ∈ alphabet s Y ^ wordLength s := by
  let M : ℤ := ⌈exp Y⌉₊
  have hm : exp Y ≤ M := by rw [show (M:ℝ) = (⌈exp Y⌉₊:ℝ) by simp [M]]; exact Nat.le_ceil _
  have hm' : (M:ℝ) ≤ exp (Y+1) := by
    simpa only [M,Int.cast_natCast,add_comm] using ceil_exp_le hy
  refine eliminate (T:=Y) (E:=reserve s) (fun _ => True) trivial x.col_size
    (one_dvd _) (x.z_size.trans (exp_le_exp.mpr (by linarith))) ?_
  intro j v _ hv hsize
  have hr : 0 ≤ reserve s := by unfold reserve unitCost; positivity
  have hc : 0 ≤ unitCost s := by unfold unitCost; positivity
  have hj : (j.val:ℝ) ≤ s := by exact_mod_cast j.isLt.le
  have hu : j.val*reserve s + j.val ≤ maxDigit s := by
    unfold maxDigit
    linarith only [hj,mul_le_mul_of_nonneg_right hj hr]
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := digit (s:=s) hy (by positivity) hm hm' hu (hsize j)
  refine ⟨w, hw₁, trivial, ?_, hw₃⟩
  have hv' : Size Y (j.val*reserve s + j.val*unitCost s) v :=
    hsize.mono (le_add_of_nonneg_right (by positivity))
  refine (hv'.sub hw₂).mono ?_
  nlinarith only [mul_le_mul_of_nonneg_right hj hc,show reserve s = s*unitCost s + 1 from rfl]

def growth (s : ℕ) : ℝ :=
  maxDigit s + (s:ℝ)^2 + s + (s+1)*(1+(s:ℝ)^2) + 1

private theorem letter_bound {a : Mask s} (h : a ∈ alphabet s Y) :
    |(a.z:ℝ)| ≤ exp (Y+1) ∧ Size Y (maxDigit s) a.col := by
  rcases h with ⟨z,_,hz,rfl⟩|⟨z,_,hz,rfl⟩
  · refine ⟨?_,(Size.first hz Y).mono (by linarith)⟩
    change |((0:ℤ):ℝ)| ≤ _
    simp; positivity
  · exact ⟨hz,Size.zero _ _ _⟩

private theorem sum_bound {a : Mask s} (hy : 0 ≤ Y)
    {n : ℕ} (hn : (n:ℝ) ≤ exp ((s:ℝ)^2)) (h : a ∈ alphabet s Y ^ n) :
    |(a.z:ℝ)| ≤ n * exp (Y+1) ∧
    ∀ i, |(a.col i:ℝ)| ≤ n * exp (((i.val:ℝ)+1)*Y+growth s) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,Set.mem_one] at h
    simp [h]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨g,hg,k,hk,rfl⟩ := h
    have hn' : (n:ℝ) ≤ exp ((s:ℝ)^2) := le_trans
      (by exact_mod_cast (Nat.le_succ n)) hn
    obtain ⟨hg1,hg2⟩ := ih hn' hg
    obtain ⟨hk1,hk2⟩ := letter_bound hk
    constructor
    · rw [z_mul,Int.cast_add,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le ..).trans (add_le_add hg1 hk1)
    · intro i
      have hh : |(g.z:ℝ)| ≤ exp (Y+1+(s:ℝ)^2) := by
        rw [add_comm _ ((s:ℝ)^2),exp_add]
        exact hg1.trans (mul_le_mul_of_nonneg_right hn' (exp_pos _).le)
      have hs := hk2.shift hh (by positivity) (show (0:ℝ) ≤ 1+(s:ℝ)^2 by positivity)
        (by linarith)
      rw [col_mul,Pi.add_apply,Int.cast_add,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le ..).trans (add_le_add (hg2 i) (hs i))

omit [NeZero s] in
theorem length_le (hs : 1000 ≤ s) : (wordLength s:ℝ) ≤ exp ((s:ℝ)^2) := by
  unfold wordLength
  push_cast
  exact budget_length (by exact_mod_cast hs)

theorem prefix_bound {a : Mask s} (hs : 1000 ≤ s) (hy : 0 ≤ Y)
    (h : a ∈ alphabet s Y ^ wordLength s) :
    |(a.z:ℝ)| ≤ exp (Y+1+(s:ℝ)^2) ∧ Size Y (growth s+(s:ℝ)^2) a.col := by
  obtain ⟨hz,hv⟩ := sum_bound hy (length_le hs) h
  constructor
  · rw [add_comm _ ((s:ℝ)^2),exp_add]
    exact hz.trans (mul_le_mul_of_nonneg_right (length_le hs) (exp_pos _).le)
  · intro i
    rw [← add_assoc,add_comm _ ((s:ℝ)^2),exp_add]
    exact (hv i).trans (mul_le_mul_of_nonneg_right (length_le hs) (exp_pos _).le)

end ABCHeight.Filiform
