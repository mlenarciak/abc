import PolynomialSections

/-!
# Degree limits for actual homogeneous polynomials

These theorems use no Witt-section inputs. The hypotheses on `Attains`
allow an arbitrary field and an arbitrary positive degree scale.
-/

namespace ABCHeight.Descent.Check

variable {v : Profile} {k N base r a e z : ℕ} {f δ D B Ω A E X : ℝ}

theorem Plan.linear (p : Plan v k N base f δ D B Ω)
    (ht : passes v a e base z) (ha : val a = A) (he : val e = E)
    (hp : Parameters base f D B Ω A E)
    (q : Attains v k N r X) : X ≤ A*r + slack base r E := by
  have hs (i : ℕ) (hi : i ≤ base) (L : ℝ) (hl : Attains v k N i L) : L ≤ T v i := by
    rcases eq_or_lt_of_le (show 1 ≤ i from hl.1) with hm | hm
    · subst i
      simpa [T, weight, even_cost] using one_rank hl
    have hh := p.bound
    have hc := finite_ranks (by omega : i+2 ≤ N*2) (by omega) hl
    unfold T weight
    rw [ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1)]
    refine hc.trans (le_trans ?_ (val_up _ (by omega : 0 < 6*(i+2))))
    apply le_of_eq
    rw [val, Nat.cast_mul, mul_div_cancel_left₀ _ (by norm_num [unit] : (unit:ℝ) ≠ 0)]
    push_cast
    rfl
  have H := table_of_passes ht hs
  rw [ha, he] at H
  exact degree_bound hp (fun i hi L hl => (hs i hi L hl).trans (H.line i hi))
    (fun _ hr => p.advance hr) r X q

theorem Attains.prescribed (q : Attains ⟨12, 4, 4, 79, 1500⟩ 35 108 r X) :
    X ≤ 9.15712*r + slack 106 r 2 := by
  have he := prescribed_79_plan.linear prescribed_79_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) prescribed_parameters q
  exact he

theorem Attains.counting (q : Attains ⟨3, 2, 2, 43, 375⟩ 19 60 r X) :
    X ≤ 2.98686*r + slack 58 r 2 := by
  have he := counting_43_plan.linear counting_43_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) counting_parameters q
  exact he

theorem Attains.square_prescribed (q : Attains ⟨12, 4, 4, 3, 1800⟩ 0 4 r X) :
    X ≤ 14.87261*r := by
  have he := square_prescribed_plan.linear square_prescribed_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) square_prescribed_parameters q
  simpa [slack] using he

theorem Attains.square_counting (q : Attains ⟨3, 2, 2, 3, 450⟩ 0 4 r X) :
    X ≤ 4.41531*r := by
  have he := square_counting_plan.linear square_counting_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) square_counting_parameters q
  simpa [slack] using he

theorem Attains.quartic_prescribed (q : Attains ⟨12, 4, 8, 3, 1800⟩ 1 7 r X) :
    X ≤ 11.94561*r := by
  have he := quartic_prescribed_plan.linear quartic_prescribed_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) quartic_prescribed_parameters q
  simpa [slack] using he

theorem Attains.quartic_counting (q : Attains ⟨3, 2, 4, 3, 450⟩ 1 7 r X) :
    X ≤ 3.66033*r := by
  have he := quartic_counting_plan.linear quartic_counting_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) quartic_counting_parameters q
  simpa [slack] using he

theorem Attains.cubic_prescribed (q : Attains ⟨12, 4, 4, 7, 1500⟩ 1 7 r X) :
    X ≤ 11.86633*r := by
  have he := cubic_prescribed_plan.linear cubic_prescribed_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) cubic_prescribed_parameters q
  simpa [slack] using he

theorem Attains.cubic_counting (q : Attains ⟨3, 2, 2, 7, 375⟩ 1 7 r X) :
    X ≤ 3.62069*r := by
  have he := cubic_counting_plan.linear cubic_counting_table
    (by norm_num [val, unit]) (by norm_num [val, unit]) cubic_counting_parameters q
  simpa [slack] using he

end ABCHeight.Descent.Check
