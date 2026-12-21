import Mathlib
namespace PowerWitness
def Good {F : Type*} [Field F] (x : F) := x≠0 ∧ IsSquare x

theorem finite {F : Type*} [Field F] {a b : F} (two : (2:F)≠0) (three : (3:F)≠0)
    (s2 : IsSquare (2:F)) (s3 : IsSquare (3:F))
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hn : ¬(a=0 ∧ b=0)) :
    let x := (a+b)/2
    let y := (a-b)/2
    Good (x^2+y^2) ∧ Good (x^2+y^2/2) ∧ Good (x^2+2*y^2) := by
  obtain ⟨r,hr⟩ := s2
  obtain ⟨s,hs⟩ := s3
  have first : Good (1/2:F) := by
    refine ⟨div_ne_zero one_ne_zero two,⟨r/2,?_⟩⟩
    field_simp;linear_combination hr
  have second : Good (3/(2*2*2):F) := by
    refine ⟨div_ne_zero three (by exact mul_ne_zero (mul_ne_zero two two) two),⟨s*r/(2*2),?_⟩⟩
    field_simp
    linear_combination 2*hs + s^2*hr
  have third : Good (3/(2*2):F) := by
    refine ⟨div_ne_zero three (mul_ne_zero two two),⟨s/2,?_⟩⟩
    field_simp;linear_combination hs
  have one : Good (1:F) := ⟨one_ne_zero,⟨1,by ring⟩⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simp at hn
  · dsimp only
    refine ⟨?_,?_,?_⟩
    · convert first using 1; field_simp; ring
    · convert second using 1; field_simp; ring
    · convert third using 1; field_simp; ring
  · dsimp only
    refine ⟨?_,?_,?_⟩
    · convert first using 1; field_simp; ring
    · convert second using 1; field_simp; ring
    · convert third using 1; field_simp; ring
  · dsimp only
    simpa [show (1:F)+1=2 by ring,two] using And.intro one (And.intro one one)

theorem power_residues {p n r s : ℕ} [Fact p.Prime] (hp : p%24=1)
    (hn : 0<n) (hd : p-1∣n) (hc : r.Coprime s) :
    let a := (r:ZMod p)^n
    let b := (s:ZMod p)^n
    let x := (a+b)/2
    let y := (a-b)/2
    Good (x^2+y^2) ∧ Good (x^2+y^2/2) ∧ Good (x^2+2*y^2) := by
  have pp := (Fact.out : p.Prime)
  have p2 : p≠2 := by omega
  have p3 : p≠3 := by omega
  have two : (2:ZMod p)≠0 := by
    intro e;exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 e))
  have three : (3:ZMod p)≠0 := by
    intro e;exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff ..).1 e))
  have sq2 := (ZMod.exists_sq_eq_two_iff (p:=p) p2).2 (Or.inl (by omega))
  have sq3 : IsSquare (3:ZMod p) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) (by decide : 3≠2)).2
    have e : (p:ZMod 3)=1 := by apply ZMod.val_injective;change p%3=1;omega
    rw [e];exact ⟨1,by ring⟩
  have dich (z : ZMod p) : z^n=0 ∨ z^n=1 := by
    by_cases hz : z=0
    · exact Or.inl (by simp [hz,hn.ne'])
    · obtain ⟨k,hk⟩ := hd
      exact Or.inr (by rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one hz,one_pow])
  apply finite two three sq2 sq3 (dich _) (dich _)
  rintro ⟨hr,hs⟩
  exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt
    ((ZMod.natCast_eq_zero_iff ..).1 (by_contra (fun e => pow_ne_zero n e hr)))
    ((ZMod.natCast_eq_zero_iff ..).1 (by_contra (fun e => pow_ne_zero n e hs))) hc
end PowerWitness
#print axioms PowerWitness.finite
#print axioms PowerWitness.power_residues
