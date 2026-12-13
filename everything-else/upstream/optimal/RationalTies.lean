import ReducedSearch

/-! A nonintegral rational exponent cannot tie distinct height-radical pairs. -/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

def supportSize (t : RawTriple) : ℕ := radical (t.1 * t.2.1 * t.2.2)

lemma support_pos (t : RawTriple) : 0 < supportSize t :=
  Finset.prod_pos fun _ hy => (Nat.prime_of_mem_primeFactors hy).pos

lemma support_exp (t : RawTriple) (r : ℕ) : (supportSize t).factorization r ≤ 1 := by
  have he : supportSize t = UniqueFactorizationMonoid.radical (t.1*t.2.1*t.2.2) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  rw [he]
  exact Squarefree.natFactorization_le_one r UniqueFactorizationMonoid.squarefree_radical

lemma height_pos {t : RawTriple} (ht : Admissible t) : 0 < t.2.2 := by
  rw [← ht.2.2.1]
  exact Nat.add_pos_left ht.1 _

private lemma exp_dvd {p q l r : ℕ} (h : q*l + (p+q) = q*r) :
    q ∣ p := by
  have h₀ : q ∣ q*l + (p+q) := h.symm ▸ dvd_mul_right q r
  exact (Nat.dvd_add_iff_left (dvd_refl q)).mpr
    ((Nat.dvd_add_iff_right (dvd_mul_right q l)).mpr h₀)

theorem unique_support {p q : ℕ} (hq : 0 < q) (hdiv : ¬q ∣ p)
    {t u : RawTriple} (ht : Admissible t) (hu : Admissible u)
    (he : ratio ((p:ℝ)/q) t = ratio ((p:ℝ)/q) u) :
    supportSize t = supportSize u ∧ t.2.2 = u.2.2 := by
  have ht' := height_pos ht
  have hu' := height_pos hu
  have he' : t.2.2^q * supportSize u^(p+q) = u.2.2^q * supportSize t^(p+q) := by
    have hl := (compareLE_iff p hq t u).mpr he.le
    have hr := (compareLE_iff p hq u t).mpr he.ge
    simp only [compareLE,powerCode] at hl hr
    exact (of_decide_eq_true hl).antisymm (of_decide_eq_true hr)
  have ht₀ := support_pos t
  have hu₀ := support_pos u
  have hrad : supportSize t = supportSize u := by
    refine Nat.eq_of_factorization_eq ht₀.ne' hu₀.ne' (fun r => ?_)
    have h := congrArg (fun x : ℕ => x.factorization r) he'
    rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
    rcases (show (supportSize t).factorization r = 0 ∨
        (supportSize t).factorization r = 1 from by have := support_exp t r; omega) with ht|ht <;>
      rcases (show (supportSize u).factorization r = 0 ∨
        (supportSize u).factorization r = 1 from by have := support_exp u r; omega) with hu|hu <;>
      simp only [ht,hu,mul_zero,mul_one,add_zero] at h ⊢
    · exact (hdiv (exp_dvd h)).elim
    · exact (hdiv (exp_dvd h.symm)).elim
  refine ⟨hrad, ?_⟩
  rw [hrad] at he'
  have eqpow := Nat.eq_of_mul_eq_mul_right (by positivity) he'
  exact (Nat.pow_left_injective hq.ne') eqpow

theorem same_record {p q : ℕ} (hq : 0 < q) (hdiv : ¬q ∣ p)
    {t u : RawTriple} (ht : globalBest ((p:ℝ)/q) t) (hu : globalBest ((p:ℝ)/q) u) :
    (supportSize t,t.2.2) = (supportSize u,u.2.2) := by
  obtain ⟨h₁,h₂⟩ := unique_support hq hdiv ht.1 hu.1
    ((hu.2 _ ht.1).antisymm (ht.2 _ hu.1))
  rw [h₁,h₂]

#print axioms unique_support
#print axioms same_record

end ABCHeight.Direct
