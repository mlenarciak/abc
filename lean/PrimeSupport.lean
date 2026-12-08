import Mathlib.Tactic

namespace PrimeSupport

/-- Write an odd multiplier as 2j+1. Bézout gives an exact solvability test,
including the identity automorphism and arbitrary integer representatives. -/
theorem odd_fixed_iff (A H M : ℤ) :
    (∃ j : ℤ, M ∣ A*(2*j+1)-H) ↔ (Int.gcd (2*A) M : ℤ) ∣ H-A := by
  constructor
  · rintro ⟨j,z,h⟩
    have e : H-A = (2*A)*j-M*z := by linear_combination -h
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  · rintro ⟨k,h⟩
    refine ⟨Int.gcdA (2*A) M * k, -(Int.gcdB (2*A) M * k), ?_⟩
    rw [Int.gcd_eq_gcd_ab] at h
    linear_combination -h

/-- For a=2i+1, the right side is the residue of a-1 in the gcd test. -/
def key (i : ℕ) : ℕ × ℕ :=
  let g := Nat.gcd (4*i) 1024
  (g,(2*i)%g)

def bins : List (ℕ × ℕ) :=
  [(1024,0),(4,2),(8,4),(16,8),(32,16),(64,32),(128,64),
   (256,128),(512,256),(1024,512)]

def asIn (b : ℕ × ℕ) := ((List.range 512).filter (fun i => key i == b)).length
def hsIn (b : ℕ × ℕ) :=
  ((List.range 256).filter (fun h => (4*h)%b.1 == b.2)).length

set_option maxRecDepth 8192 in
theorem all_bins : (List.range 512).all (fun i => bins.contains (key i)) = true ∧
    bins.Nodup := by decide +kernel

set_option maxRecDepth 8192 in
theorem bin_sizes :
    bins.map asIn = [1,256,128,64,32,16,8,4,2,1] ∧
    bins.map hsIn = [1,0,128,64,32,16,8,4,2,1] := by decide +kernel

theorem fixed_numerator : ((bins.map asIn).zipWith (· * ·) (bins.map hsIn)).sum = 21846 := by
  rw [bin_sizes.1, bin_sizes.2]
  decide

theorem reduced_density : (21846 : ℚ)/(512*256) = 10923/65536 ∧
    512*256 = (131072 : ℕ) ∧ Nat.Coprime 10923 65536 := by norm_num

end PrimeSupport

#print axioms PrimeSupport.odd_fixed_iff
#print axioms PrimeSupport.all_bins
#print axioms PrimeSupport.bin_sizes
#print axioms PrimeSupport.fixed_numerator
#print axioms PrimeSupport.reduced_density
