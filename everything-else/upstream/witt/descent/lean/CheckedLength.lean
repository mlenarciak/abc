import RealTable
import IntegerChecks

/-!
# Length consequences of the normalized polynomial inequalities

`SectionData` lists the mathematical inputs. It does not assert existence of
a Witt polynomial. The concrete theorems below quantify over every family
that satisfies these inputs. The last section index is `n+1`.
-/

noncomputable section

open Real

namespace ABCHeight.Descent.Check

/-- After normalization by the two-variable degree and by epsilon,
the weights at low rank are bounded by `T` and the initial section
degrees by `U`. The polynomial descent supplies the prefix step. -/
structure SectionData (v : Profile) (base : ℕ) (f D B Ω : ℝ)
    (F : ℕ → ℝ → Prop) (S d : ℕ → ℝ) (n : ℕ) (ε : ℝ) : Prop where
  length : 2 ≤ n
  eps : 0 < ε
  small_eps : ε < 1/100
  energy : Energy F S d n (val (v.initial*100000)) ε
  initial : ∀ i, 2 ≤ i → i ≤ n → i ≤ base → d (i+1) ≤ U v i
  ranks : ∀ i ≤ base, ∀ L, F i L → L ≤ T v i
  step : ∀ i > base, PrefixStep F i base f D B Ω

variable {F : ℕ → ℝ → Prop} {S d : ℕ → ℝ} {n : ℕ} {ε : ℝ}

theorem checked_length {v : Profile} {a e base z : ℕ} {f D B Ω A E κ : ℝ}
    (h : SectionData v base f D B Ω F S d n ε)
    (ht : passes v a e base z) (ha : val a = A) (he : val e = E)
    (hp : Parameters base f D B Ω A E) (hA : 0 < A)
    (hk : val z ≤ ceiling A κ (base+1)) :
    1/(2*A*ε) + κ ≤ log ((n:ℝ)+1) := by
  have H := table_of_passes ht h.ranks
  rw [ha, he] at H
  exact H.length h.energy h.initial h.length h.eps h.small_eps hp hA h.step hk

theorem length_prescribed_79
    (h : SectionData ⟨12, 4, 4, 79, 1500⟩ 106 (1/108) (8.661451) (2*8.661451) (3/2) F S d n ε) :
    1/(18.31424*ε) - 0.464 ≤ log ((n:ℝ)+1) := by
  have hk : val 758350000 ≤ ceiling 9.15712 (-0.464) ((106:ℕ) + (1:ℝ)) := by
    have hval := prescribed_79
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h prescribed_79_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) prescribed_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_prescribed_101
    (h : SectionData ⟨12, 4, 4, 101, 1500⟩ 106 (1/108) (8.661451) (2*8.661451) (3/2) F S d n ε) :
    1/(18.31424*ε) - 0.461 ≤ log ((n:ℝ)+1) := by
  have hk : val 757870000 ≤ ceiling 9.15712 (-0.461) ((106:ℕ) + (1:ℝ)) := by
    have hval := prescribed_101
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h prescribed_101_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) prescribed_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_counting_43
    (h : SectionData ⟨3, 2, 2, 43, 375⟩ 58 (1/60) (2.727001) (2*2.727001) (3/8) F S d n ε) :
    1/(5.97372*ε) - 0.083 ≤ log ((n:ℝ)+1) := by
  have hk : val 189270000 ≤ ceiling 2.98686 (-0.083) ((58:ℕ) + (1:ℝ)) := by
    have hval := counting_43
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h counting_43_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) counting_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_counting_101
    (h : SectionData ⟨3, 2, 2, 101, 375⟩ 58 (1/60) (2.727001) (2*2.727001) (3/8) F S d n ε) :
    1/(5.97372*ε) - 0.069 ≤ log ((n:ℝ)+1) := by
  have hk : val 188440000 ≤ ceiling 2.98686 (-0.069) ((58:ℕ) + (1:ℝ)) := by
    have hval := counting_101
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h counting_101_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) counting_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_square_prescribed
    (h : SectionData ⟨12, 4, 4, 3, 1800⟩ 6 (1/4) (45/8) (2*(45/8)+12) (3/2) F S d n ε) :
    1/(29.74522*ε) - 0.256 ≤ log ((n:ℝ)+1) := by
  have hk : val 377960000 ≤ ceiling 14.87261 (-0.256) ((6:ℕ) + (1:ℝ)) := by
    have hval := square_prescribed
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h square_prescribed_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) square_prescribed_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_square_counting
    (h : SectionData ⟨3, 2, 2, 3, 450⟩ 6 (1/4) (27/16) (2*(27/16)+9/2) (3/8) F S d n ε) :
    1/(8.83062*ε) - 0.112 ≤ log ((n:ℝ)+1) := by
  have hk : val 99450000 ≤ ceiling 4.41531 (-0.112) ((6:ℕ) + (1:ℝ)) := by
    have hval := square_counting
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h square_counting_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) square_counting_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_quartic_prescribed
    (h : SectionData ⟨12, 4, 8, 3, 1800⟩ 12 (1/7) (657/98) (2*(657/98)+114/7) (3/2) F S d n ε) :
    1/(23.89122*ε) - 0.415 ≤ log ((n:ℝ)+1) := by
  have hk : val 482040000 ≤ ceiling 11.94561 (-0.415) ((12:ℕ) + (1:ℝ)) := by
    have hval := quartic_prescribed
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h quartic_prescribed_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) quartic_prescribed_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_quartic_counting
    (h : SectionData ⟨3, 2, 4, 3, 450⟩ 12 (1/7) (405/196) (2*(405/196)+93/14) (3/8) F S d n ε) :
    1/(7.32066*ε) - 0.199 ≤ log ((n:ℝ)+1) := by
  have hk : val 131890000 ≤ ceiling 3.66033 (-0.199) ((12:ℕ) + (1:ℝ)) := by
    have hval := quartic_counting
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h quartic_counting_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) quartic_counting_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_cubic_prescribed
    (h : SectionData ⟨12, 4, 4, 7, 1500⟩ 12 (1/7) (1305/196) (2*(1305/196)+102/7) (3/2) F S d n ε) :
    1/(23.73266*ε) - 0.192 ≤ log ((n:ℝ)+1) := by
  have hk : val 425720000 ≤ ceiling 11.86633 (-0.192) ((12:ℕ) + (1:ℝ)) := by
    have hval := cubic_prescribed
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h cubic_prescribed_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) cubic_prescribed_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

theorem length_cubic_counting
    (h : SectionData ⟨3, 2, 2, 7, 375⟩ 12 (1/7) (801/392) (2*(801/392)+81/14) (3/8) F S d n ε) :
    1/(7.24138*ε) + 0.007 ≤ log ((n:ℝ)+1) := by
  have hk : val 115480000 ≤ ceiling 3.62069 (0.007) ((12:ℕ) + (1:ℝ)) := by
    have hval := cubic_counting
    norm_num [val, unit] at hval ⊢
    exact hval
  have hw := checked_length h cubic_counting_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) cubic_counting_parameters (by norm_num) hk
  norm_num at hw ⊢
  linarith only [hw]

end ABCHeight.Descent.Check
