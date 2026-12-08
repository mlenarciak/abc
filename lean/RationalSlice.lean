import Mathlib.Tactic
import Mathlib.RingTheory.Radical.NatInt

namespace RationalSlice
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R]

def S (s t : R) := 3*t^2*s
def T (s t : R) := s^3-t^3
def X (s t : R) := T s t*(2*(S s t)^3+(T s t)^3)
def Y (s t : R) := S s t*(4*(T s t)^3-(S s t)^3)
def Z (s t : R) := (S s t)^6+10*(S s t)^3*(T s t)^3-2*(T s t)^6
def root (s t : R) := -s^6-10*s^3*t^3+2*t^6

theorem integral_root (s t : R) :
    (root s t)^3-3*X s t*root s t+Z s t=0 := by
  unfold root X Z S T
  ring

theorem square_slice (s t : R) :
    4*(X s t)^3-(Y s t)^3=(Z s t)^2 := by
  unfold X Y Z
  ring

-- The degrees of these four factors are respectively 2, 9, 3, 12.
-- Their product has degree 26; multiplying by (2s³+t³) gives degree 29.
def cofactor (s t : R) :=
  (s^2+s*t+t^2)*(2*(S s t)^3+(T s t)^3)*(s^3-4*t^3)*
    (X s t-Y s t)*(2*s^3+t^3)
def reduced (s t : R) := 3*s*t*(s-t)*cofactor s t
def repeated (s t : R) := t*(2*s^3+t^3)

theorem support_factor (s t : R) :
    X s t*Y s t*(X s t-Y s t)=reduced s t*repeated s t := by
  unfold reduced cofactor X Y repeated S T
  ring

theorem repeated_dvd (s t : R) : repeated s t ∣ reduced s t := by
  refine ⟨3*s*(s-t)*(s^2+s*t+t^2)*(2*(S s t)^3+(T s t)^3)*
    (s^3-4*t^3)*(X s t-Y s t), ?_⟩
  unfold repeated reduced cofactor
  ring

theorem radical_support (s t : ℤ) (hn : reduced s t ≠ 0) :
    radical (X s t*Y s t*(X s t-Y s t)).natAbs = radical (reduced s t).natAbs := by
  rw [support_factor, Int.natAbs_mul]
  let a := (reduced s t).natAbs
  let b := (repeated s t).natAbs
  change radical (a*b) = radical a
  have ha : a ≠ 0 := by simpa [a] using hn
  obtain ⟨d,hd⟩ := repeated_dvd s t
  have hab : b ∣ a := ⟨d.natAbs, by simp [a,b,hd,Int.natAbs_mul]⟩
  have hb : b ≠ 0 := by rintro h; simp_all
  apply Nat.dvd_antisymm
  · have hdiv : a*b ∣ a^2 := by simpa [pow_two] using (Nat.mul_dvd_mul_left a hab)
    simpa [radical_pow] using (radical_dvd_radical hdiv (pow_ne_zero 2 ha))
  · exact radical_dvd_radical (dvd_mul_right a b) (mul_ne_zero ha hb)

/-- A common zero of the intermediate coordinates in a projective chart
must have residue characteristic three and s³=t³. -/
theorem intermediate_primitive {K : Type*} [Field K] (s t : K)
    (hp : s ≠ 0 ∨ t ≠ 0) (h3 : (3:K)=0 → s^3 ≠ t^3) :
    S s t ≠ 0 ∨ T s t ≠ 0 := by
  by_contra! h
  have he : s^3=t^3 := sub_eq_zero.mp h.2
  have hs : s ≠ 0 := by
    intro es
    have et := hp.resolve_left (by simp [es])
    exact pow_ne_zero 3 et (by simpa [es] using he.symm)
  have ht : t ≠ 0 := by
    intro et
    exact pow_ne_zero 3 hs (by simpa [et] using he)
  exact (mul_ne_zero (mul_ne_zero (fun e => h3 e he) (pow_ne_zero _ ht)) hs) h.1

theorem output_primitive {K : Type*} [Field K] (s t : K)
    (hp : s ≠ 0 ∨ t ≠ 0) (h3 : (3:K)=0 → s^3 ≠ t^3) :
    X s t ≠ 0 ∨ Y s t ≠ 0 := by
  have hi := intermediate_primitive s t hp h3
  by_contra! h
  obtain ⟨hx,hy⟩ := h
  unfold X at hx
  unfold Y at hy
  by_cases hs : S s t=0
  · simp [hs] at hx
    tauto
  by_cases ht : T s t=0
  · simp [ht] at hy
    tauto
  have he := (mul_eq_zero.mp hx).resolve_left ht
  have hf := (mul_eq_zero.mp hy).resolve_left hs
  have h9 : (3:K)^2*(T s t)^3=0 := by linear_combination he+2*hf
  have hn : (3:K) ≠ 0 := by
    intro e
    exact hs (by simp [S,e])
  exact (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ ht)) h9

end RationalSlice
#print axioms RationalSlice.integral_root
#print axioms RationalSlice.square_slice
#print axioms RationalSlice.support_factor
#print axioms RationalSlice.repeated_dvd
#print axioms RationalSlice.radical_support

#print axioms RationalSlice.intermediate_primitive
#print axioms RationalSlice.output_primitive
