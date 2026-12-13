import PythagoreanABC

/-! The primitive Pythagorean family with consecutive even leg and hypotenuse
has precisely the strength of abc restricted to pairs of consecutive integers. -/

namespace Iut.ProofWork.CuspConsecutiveABC

open UniqueFactorizationMonoid
open private Iut.ProofWork.Pythagorean.absorb_cost from PythagoreanABC

def oddLeg (n : ℕ) := 2*n+1
def evenLeg (n : ℕ) := 2*n*(n+1)
def hyp (n : ℕ) := evenLeg n+1
def sides (n : ℕ) := oddLeg n*evenLeg n*hyp n
def consecutiveInput (n : ℕ) := 4*evenLeg n*hyp n

theorem triangle {n : ℕ} (hn : 0 < n) :
    0 < oddLeg n ∧ 0 < evenLeg n ∧ (oddLeg n).Coprime (evenLeg n) ∧
    (oddLeg n)^2+(evenLeg n)^2=(hyp n)^2 := by
  have hid : (oddLeg n)^2=2*evenLeg n+1 := by unfold oddLeg evenLeg; ring
  refine ⟨by unfold oddLeg; positivity, by unfold evenLeg; positivity, ?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hx hy
    have hd := dvd_pow hx (by decide : 2 ≠ 0)
    rw [hid] at hd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hy 2)).mpr hd)
  · rw [hid,hyp]; ring

theorem cusp_transfer (n : ℕ) :
    (n+1)^4 ≤ (hyp n)^2 ∧
    radical (sides n) ≤ 8*radical (n*(n+1))*(n+1)^3 := by
  have hzlo : (n+1)^2 ≤ hyp n := by unfold hyp evenLeg; nlinarith
  have hzhi : hyp n ≤ 2*(n+1)^2 := by unfold hyp evenLeg; nlinarith
  have hxhi : oddLeg n ≤ 2*(n+1) := by unfold oddLeg; omega
  let extra := 2*oddLeg n*hyp n
  have hfac : sides n = (n*(n+1))*extra := by dsimp [sides,extra,evenLeg]; ring
  have hpos : 0 < extra := by dsimp [extra,oddLeg,hyp]; positivity
  have hxi : extra ≤ 8*(n+1)^3 := calc
    _ ≤ 2*(2*(n+1))*(2*(n+1)^2) := by unfold extra; gcongr
    _ = _ := by ring
  constructor
  · calc (n+1)^4 = ((n+1)^2)^2 := by ring
         _ ≤ _ := Nat.pow_le_pow_left hzlo 2
  · rw [hfac]
    calc
      _ ≤ radical (n*(n+1))*radical extra := Nat.le_of_dvd
          (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd
      _ ≤ radical (n*(n+1))*(8*(n+1)^3) := Nat.mul_le_mul_left _
          ((Nat.radical_le_self_iff.mpr hpos.ne').trans hxi)
      _ = _ := by ring

theorem fourth_power_input (n : ℕ) :
    consecutiveInput n + 1 = (oddLeg n)^4 := by
  unfold consecutiveInput hyp evenLeg oddLeg; ring

/-- Substitution of the consecutive pair (u⁴−1,u⁴) preserves the full radical. -/
theorem radical_fourth_power_input {n : ℕ} (hn : 0 < n) :
    radical (consecutiveInput n*(consecutiveInput n+1)) = radical (sides n) := by
  have hsp : 0 < sides n := by dsimp [sides,hyp,evenLeg,oddLeg]; positivity
  have hqp : 0 < consecutiveInput n := by dsimp [consecutiveInput,hyp,evenLeg]; positivity
  apply Nat.dvd_antisymm
  · have hdiv : consecutiveInput n*(consecutiveInput n+1) ∣ (sides n)^4 := by
      refine ⟨2*(n*(n+1))^3*(hyp n)^3, ?_⟩
      rw [fourth_power_input]
      unfold sides consecutiveInput evenLeg; ring
    simpa only [radical_pow _ (by decide : (4:ℕ) ≠ 0)] using
      radical_dvd_radical hdiv (pow_ne_zero _ hsp.ne')
  · apply radical_dvd_radical _ (by positivity)
    refine ⟨4*(oddLeg n)^3, ?_⟩
    rw [fourth_power_input]
    unfold sides consecutiveInput; ring

def ConsecutiveABC : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, 0 < n →
    ((n+1 : ℕ) : ℝ) ≤ K*((radical (n*(n+1)) : ℕ) : ℝ)^(1+ε)

def CuspABC : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, 0 < n →
    (hyp n : ℝ)^2 ≤ K*((radical (sides n) : ℕ) : ℝ)^(1+ε)

theorem cuspABC_iff_consecutiveABC : CuspABC ↔ ConsecutiveABC := by
  constructor
  · intro h ε hε
    let δ := ε/(4+3*ε)
    let t := (4+3*ε)/4
    have hden : 0 < 4+3*ε := by linarith
    have hd : 0 < δ := div_pos hε hden
    have ht : 0 < t := by dsimp [t]; positivity
    have he : (1+δ)*t = 1+ε := by dsimp [δ,t]; field_simp; ring
    have hs : (1-3*δ)*t = 1 := by dsimp [δ,t]; field_simp; ring
    obtain ⟨C,hC⟩ := h δ hd
    let K := max 1 C
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨Real.exp (t*(Real.log K+(1+δ)*Real.log 8)), fun n hn => ?_⟩
    let R : ℝ := (radical (n*(n+1)) : ℕ)
    let S : ℝ := (radical (sides n) : ℕ)
    have hR : 0<R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
    have hS : 0<S := by dsimp [S]; exact_mod_cast Nat.radical_pos _
    let c : ℝ := (n+1 : ℕ)
    have hc : 0 < c := by dsimp [c]; positivity
    change c ≤ _*R^(1+ε)
    apply Iut.ProofWork.Pythagorean.absorb_cost hK hc hR ht he hs
    obtain ⟨hbig,hrad⟩ := cusp_transfer n
    calc
      c^4 ≤ (hyp n:ℝ)^2 := by dsimp [c]; exact_mod_cast hbig
      _ ≤ C*S^(1+δ) := hC n hn
      _ ≤ K*S^(1+δ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hS.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS.le
        (by dsimp [S,R,c]; exact_mod_cast hrad : S ≤ 8*R*c^3) (by linarith)) hK.le
  · intro h ε hε
    obtain ⟨K,hK⟩ := h ε hε
    refine ⟨K, fun n hn => ?_⟩
    have hqp : 0 < consecutiveInput n := by dsimp [consecutiveInput,hyp,evenLeg]; positivity
    have h := hK _ hqp
    rw [radical_fourth_power_input hn] at h
    have hz : (hyp n)^2 ≤ consecutiveInput n+1 := by
      dsimp [consecutiveInput,hyp]; nlinarith [sq_nonneg (evenLeg n)]
    exact (show (hyp n:ℝ)^2 ≤ (consecutiveInput n+1 : ℕ) by exact_mod_cast hz).trans h

#print axioms radical_fourth_power_input
#print axioms cuspABC_iff_consecutiveABC
end Iut.ProofWork.CuspConsecutiveABC
