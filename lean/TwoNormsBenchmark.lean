import TwoNorms

/-!
The actual benchmark is one slice of the single norm. Even an exponent
strictly below 3/8 on this slice suffices to rule out large square hits.
-/

namespace TwoNorms.Benchmark
open UniqueFactorizationMonoid

def F (b : ℕ) := 169*(29^b)^2+1

def Hits (b h : ℕ) : Prop := h^2 ∣ F b ∧ (29^b)^3 ≤ h^4

/-- Only h satisfying the size cutoff have to be tested. -/
def Restricted (α : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ b h : ℕ, Hits b h → (h:ℝ) ≤ K * (F b:ℝ)^α

theorem norm_eq (b : ℕ) : sumSq (13*29^b) 1 = F b := by unfold sumSq F; ring

theorem radical_le (b : ℕ) : radical (13*29^b*1) ≤ 377 := by
  rw [mul_one]
  have h : 13*29^b ∣ (13*29)^(b+1) := by
    refine ⟨13^b*29,?_⟩
    rw [mul_pow,pow_succ,pow_succ]
    ring
  have H := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical h (by positivity))
  rw [radical_pow _ (by omega)] at H
  exact H.trans (Nat.radical_le_self_iff.mpr (by decide))

theorem all_divisors (hs : SquareBound sumSq) {α : ℝ} (ha : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ b h : ℕ, h^2 ∣ F b → (h:ℝ) ≤ K * (F b:ℝ)^α := by
  obtain ⟨C,hC,hb⟩ := hs α ha
  refine ⟨C*377,by positivity,?_⟩
  intro b h hh
  rw [← norm_eq] at hh
  have H := hb _ _ _ (by positivity) (by decide) (Nat.coprime_one_right _) hh
  rw [norm_eq] at H
  have hr : ((radical (13*29^b*1) : ℕ) : ℝ) ≤ 377 := by exact_mod_cast radical_le b
  exact H.trans (by gcongr)

theorem of_single (hs : SquareBound sumSq) {α : ℝ} (ha : 0 < α) : Restricted α := by
  obtain ⟨K,hK,hb⟩ := all_divisors hs ha
  exact ⟨K,hK,fun b h hh => hb b h hh.1⟩

theorem strict_cutoff {α : ℝ} (ha : 0 ≤ α) (ha' : α < 3/8) (hs : Restricted α) :
    {b : ℕ | ∃ h, Hits b h}.Finite := by
  obtain ⟨K,hK,hb⟩ := hs
  have hd : 0 < 3-8*α := by linarith
  let L : ℝ := K * (170:ℝ)^α
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((L^4)^(1/(3-8*α)))
  apply (Set.finite_Iio n).subset
  rintro b ⟨h,hh⟩
  let x := 29^b
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hf : F b ≤ 170*x^2 := by
    have H : 1 ≤ x^2 := Nat.one_le_pow _ _ hx
    change 169*x^2+1 ≤ 170*x^2
    omega
  have H : (h:ℝ) ≤ L*(x:ℝ)^(2*α) := by
    calc
      _ ≤ K*(F b:ℝ)^α := hb b h hh
      _ ≤ K*((170:ℝ)*(x:ℝ)^2)^α := by gcongr; exact_mod_cast hf
      _ = _ := by
        dsimp [L]
        rw [Real.mul_rpow (by norm_num) (by positivity),Real.rpow_mul hx'.le]
        norm_num
        ring
  have H' : (x:ℝ)^(3-8*α) ≤ L^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < (x:ℝ)^(8*α) by positivity)
    calc
      (x:ℝ)^(3-8*α)*(x:ℝ)^(8*α) = (x:ℝ)^3 := by rw [← Real.rpow_add hx',sub_add_cancel]; norm_num
      _ ≤ (h:ℝ)^4 := by exact_mod_cast hh.2
      _ ≤ (L*(x:ℝ)^(2*α))^4 := by gcongr
      _ = L^4*(x:ℝ)^(8*α) := by
        rw [mul_pow,← Real.rpow_natCast ((x:ℝ)^(2*α)) 4,← Real.rpow_mul hx'.le]
        congr 2
        ring
  have hup := Real.rpow_le_rpow (Real.rpow_nonneg hx'.le _) H'
    (show 0 ≤ 1/(3-8*α) by positivity)
  rw [← Real.rpow_mul hx'.le,mul_one_div_cancel hd.ne',Real.rpow_one] at hup
  have hbx : b < x := Nat.lt_pow_self (by decide : 1 < 29)
  exact lt_trans hbx (show x < n by exact_mod_cast hup.trans_lt hn)

theorem benchmark_of_integer (h : Iut.ClassicalABC) : {b : ℕ | ∃ d, Hits b d}.Finite :=
  strict_cutoff (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (of_single (integerABC_iff_single.mp h) (by norm_num))

#print axioms strict_cutoff
#print axioms benchmark_of_integer

end TwoNorms.Benchmark
