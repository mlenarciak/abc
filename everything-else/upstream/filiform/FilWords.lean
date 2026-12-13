module

public import FilLeading
public import OAI.NumberTheory.ABC.Transport.BoxSpec

/-!
Letters of the two kinds have separate size bounds. A common divisibility
constraint is used for the congruence repair and is vacuous for the bulk.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real
open scoped Pointwise
open OAI.NumberTheory.ABC.Transport (wordLength)

variable {s n : ℕ} [NeZero s] {d : ℤ} {X Y : ℝ} {a : Mask s} {v : Vec s}

def letters (s : ℕ) [NeZero s] (d : ℤ) (X Y : ℝ) : Set (Mask s) :=
  {a | (∃ x : ℤ, d ∣ x ∧ |(x:ℝ)| ≤ exp X ∧ a = A s x) ∨
       (∃ y : ℤ, d ∣ y ∧ |(y:ℝ)| ≤ exp Y ∧ a = B s y)}

theorem one_letters : (1 : Mask s) ∈ letters s d X Y :=
  Or.inr ⟨0, dvd_zero _, by simpa using (exp_pos Y).le, rfl⟩

theorem inv_letters_pow (h : a ∈ letters s d X Y ^ n) :
    a⁻¹ ∈ letters s d X Y ^ n := by
  have hs : (letters s d X Y)⁻¹ ⊆ letters s d X Y := by
    rintro g (⟨t,hd,ht,hg⟩|⟨t,hd,ht,hg⟩)
    · exact Or.inl ⟨-t, dvd_neg.mpr hd, by simpa using ht, by rw [A_neg, ← hg, inv_inv]⟩
    · exact Or.inr ⟨-t, dvd_neg.mpr hd, by simpa using ht, by rw [B_neg, ← hg, inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h

theorem bend_cost {z : ℤ} (hz : d ∣ z) (hu : |(z:ℝ)| ≤ exp Y)
    (hn : 0 < n) (hv : vector v ∈ letters s d X Y ^ n) :
    vector (bend z v) ∈ letters s d X Y ^ (4*n : ℕ) := by
  have hz' : B s z ∈ letters s d X Y ^ n := Set.subset_pow one_letters hn.ne'
    (show B s z ∈ letters s d X Y from Or.inr ⟨z,hz,hu,rfl⟩)
  rw [vector_bend, show 4*n=n+n+n+n by omega, pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hz' hv) (inv_letters_pow hz'))
    (inv_letters_pow hv)

theorem letter_simple (hs : 2 ≤ s) (h : a ∈ letters s d X Y) :
    ∃ (i : Fin s) (t : ℤ), d ∣ t ∧ |(t:ℝ)| ≤ exp (max X Y) ∧ a = simple i t := by
  rcases h with ⟨x,hd,hx,rfl⟩|⟨y,hd,hy,rfl⟩
  · exact ⟨0, x, hd, hx.trans (exp_le_exp.mpr (le_max_left ..)), by simp [simple]⟩
  · have hh : (⟨1,by omega⟩ : Fin s) ≠ 0 := by
      intro he
      have : 1 = 0 := congrArg Fin.val he
      omega
    exact ⟨⟨1,by omega⟩, y, hd, hy.trans (exp_le_exp.mpr (le_max_right ..)), by simp [simple,hh]⟩

theorem fitting_length (s : ℕ) : s * 8^s + 1 ≤ wordLength s := by
  unfold wordLength
  have h : 1 ≤ 8^s := Nat.one_le_pow _ _ (by decide)
  have he := Nat.mul_le_mul_right (8^s) (show s+1 ≤ (s+1)^2 by nlinarith)
  rw [Nat.succ_mul] at he
  exact (Nat.add_le_add_left h _).trans he

/-- Eliminate in increasing degree. The local witness supplies one
correction of input coefficient j and a bound on the new residual. -/
theorem eliminate {T E : ℝ} (P : Vec s → Prop)
    (hin : P a.col) (hv : Size T 0 a.col)
    (hz : d ∣ a.z) (hb : |(a.z:ℝ)| ≤ exp Y)
    (step : ∀ (j : Fin s) (v : Vec s), P v → Low j.val v → Size T (j.val*E) v →
      ∃ w, Lead j.val (v j) w ∧ P (v-w) ∧ Size T ((j.val+1)*E) (v-w) ∧
        vector w ∈ letters s d X Y ^ ((8:ℕ)^j.val)) :
    a ∈ letters s d X Y ^ wordLength s := by
  let L := letters s d X Y
  have aux (n : ℕ) (hn : n ≤ s) :
      ∃ v, P v ∧ Low n v ∧ Size T (n*E) v ∧ vector (a.col-v) ∈ L^(n*8^s) := by
    induction n with
    | zero =>
      refine ⟨a.col, hin, fun _ h => (Nat.not_lt_zero _ h).elim, ?_, ?_⟩
      · simpa only [Nat.cast_zero,zero_mul] using hv
      · simp only [sub_self,vector_zero,zero_mul,pow_zero,Set.mem_one]
    | succ n ih =>
      obtain ⟨v,hv1,hv2,hv3,hv4⟩ := ih (by omega)
      let j : Fin s := ⟨n,hn⟩
      obtain ⟨w,hw1,hw2,hw3,hw4⟩ := step j v hv1 hv2 hv3
      have hh : Lead n (v j) v := ⟨hv2, fun i e => congrArg v (Fin.ext e)⟩
      refine ⟨v-w,hw2,hh.sub hw1, ?_, ?_⟩
      · rw [Nat.cast_succ]; exact hw3
      · rw [show a.col-(v-w)=a.col-v+w by abel, vector_add, Nat.succ_mul, pow_add]
        refine Set.mul_mem_mul hv4 (Set.pow_subset_pow_right one_letters ?_ hw4)
        exact Nat.pow_le_pow_right (by decide : 0 < 8) (by exact j.isLt.le)
  obtain ⟨v,_,hl,_,hcost⟩ := aux s le_rfl
  rw [hl.done, sub_zero] at hcost
  have he : a = vector a.col * B s a.z := by
    apply Mask.ext <;> simp [vector,B]
  apply Set.pow_subset_pow_right one_letters (fitting_length s)
  rw [pow_succ]
  exact he.symm ▸ Set.mul_mem_mul hcost (show B s a.z ∈ L from Or.inr ⟨a.z,hz,hb,rfl⟩)

end ABCHeight.Filiform
