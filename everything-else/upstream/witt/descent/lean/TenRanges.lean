import PolynomialSections

/-!
# Ten explicit estimates for sequences of admissible polynomials

For a sequence ending at `n+1` the logarithmic length is `log (n+1)`.
Each theorem uses a different collection of shifts or a different
lower bound on the prime.
-/

open Real

namespace ABCHeight.Descent.Check

variable {d : ℕ → ℝ} {n : ℕ} {ε : ℝ}

theorem Sections.prescribed_79 (q : Sections ⟨12, 4, 4, 79, 1500⟩ 35 108 d n ε) :
    1/(18.31424*ε) - 0.464 ≤ log ((n:ℝ)+1) :=
  length_prescribed_79 ((q.orders prescribed_79_plan).data (by decide))

theorem Sections.prescribed_101 (q : Sections ⟨12, 4, 4, 101, 1500⟩ 35 108 d n ε) :
    1/(18.31424*ε) - 0.461 ≤ log ((n:ℝ)+1) :=
  length_prescribed_101 ((q.orders prescribed_101_plan).data (by decide))

theorem Sections.counting_43 (q : Sections ⟨3, 2, 2, 43, 375⟩ 19 60 d n ε) :
    1/(5.97372*ε) - 0.083 ≤ log ((n:ℝ)+1) :=
  length_counting_43 ((q.orders counting_43_plan).data (by decide))

theorem Sections.counting_101 (q : Sections ⟨3, 2, 2, 101, 375⟩ 19 60 d n ε) :
    1/(5.97372*ε) - 0.069 ≤ log ((n:ℝ)+1) :=
  length_counting_101 ((q.orders counting_101_plan).data (by decide))

theorem Sections.square_prescribed (q : Sections ⟨12, 4, 4, 3, 1800⟩ 0 4 d n ε) :
    1/(29.74522*ε) - 0.256 ≤ log ((n:ℝ)+1) :=
  length_square_prescribed ((q.orders square_prescribed_plan).data (by decide))

theorem Sections.square_counting (q : Sections ⟨3, 2, 2, 3, 450⟩ 0 4 d n ε) :
    1/(8.83062*ε) - 0.112 ≤ log ((n:ℝ)+1) :=
  length_square_counting ((q.orders square_counting_plan).data (by decide))

theorem Sections.quartic_prescribed (q : Sections ⟨12, 4, 8, 3, 1800⟩ 1 7 d n ε) :
    1/(23.89122*ε) - 0.415 ≤ log ((n:ℝ)+1) :=
  length_quartic_prescribed ((q.orders quartic_prescribed_plan).data (by decide))

theorem Sections.quartic_counting (q : Sections ⟨3, 2, 4, 3, 450⟩ 1 7 d n ε) :
    1/(7.32066*ε) - 0.199 ≤ log ((n:ℝ)+1) :=
  length_quartic_counting ((q.orders quartic_counting_plan).data (by decide))

theorem Sections.cubic_prescribed (q : Sections ⟨12, 4, 4, 7, 1500⟩ 1 7 d n ε) :
    1/(23.73266*ε) - 0.192 ≤ log ((n:ℝ)+1) :=
  length_cubic_prescribed ((q.orders cubic_prescribed_plan).data (by decide))

theorem Sections.cubic_counting (q : Sections ⟨3, 2, 2, 7, 375⟩ 1 7 d n ε) :
    1/(7.24138*ε) + 0.007 ≤ log ((n:ℝ)+1) :=
  length_cubic_counting ((q.orders cubic_counting_plan).data (by decide))

end ABCHeight.Descent.Check
