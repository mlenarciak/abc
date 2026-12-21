import PrescribedOrders

/-!
# Large primes with prescribed orders, on every triple in the restricted family

The lcm condition excludes all odd primes up to the cutoff. The squarefree
part of the cubic factor is divisible by 2 times the product of j+3
distinct odd primes with the indicated order and residue conditions.
-/

namespace TriangleArticle.Prescribed

open FourMarks
open TriangleKernel (F)
open FreshFactor (sf)
variable {T x y z k i j p q r s a b : ℕ}

theorem Restricted.clean (h : Restricted T k x y z) (hp : p.Prime)
    (h₂ : p ≠ 2) (hd : p ∣ F (x^2) (y^2)) : T < p := by
  by_contra! hle
  have hy := (dvd_period hp.pos hle).trans h.1
  exact h.fam.no_overlap hp h₂ hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _)

theorem Witness.sf_dvd (w : Witness p a) (ha : 0 < a) : p ∣ sf a := by
  have ht := TriangleKernel.parity ha p
  have hh := Nat.odd_iff.mp w.2.2
  by_contra hn
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at ht
  omega

private theorem neq_of_coprime (ha : Witness p a) (hb : Witness q b)
    (hc : a.Coprime b) : p ≠ q := by
  rintro rfl
  exact Nat.not_coprime_of_dvd_of_dvd ha.1.one_lt ha.2.1 hb.2.1 hc

private theorem prod_primes {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (hin : Function.Injective f)
    (hp : ∀ l, (f l).Prime) (hd : ∀ l, f l ∣ a) (S : Finset ι) : (∏ l ∈ S, f l) ∣ a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert l S hl ih =>
    rw [Finset.prod_insert hl]
    have hc : (∏ t ∈ S, f t).Coprime (f l) := by
      apply Nat.Coprime.prod_left
      intro t ht
      exact (Nat.coprime_primes (hp _) (hp _)).mpr fun e => hl (hin e ▸ ht)
    exact hc.symm.mul_dvd_of_dvd_of_dvd (hd l) ih

theorem other_two (f : Family x y z) (hy : 2 ∣ y) :
    ∃ q b, Witness q (2*x^2+y^2) ∧ Witness b (x^2+2*y^2) ∧
      3 < q ∧ 3 < b ∧ (q%24=1 ∨ q%24=11) ∧ (b%24=1 ∨ b%24=19) := by
  have hr := residues f
  have hx := f.pos
  have he : 2*x^2+y^2=2*((2*x^2+y^2)/2) := by omega
  have ht : 0 < (2*x^2+y^2)/2 := by have := pow_pos hx 2; omega
  obtain ⟨q,hq⟩ := odd_prime ht ((nonsquares f).2.2 _ he)
  obtain ⟨b,hb⟩ := odd_prime (by positivity) (nonsquares f).2.1
  have hqm : 3 < q := by
    have := hq.1.two_le
    have := hq.2.1
    by_contra! hn
    interval_cases q <;> omega
  have hbm : 3 < b := by
    have := hb.1.two_le
    have := hb.2.1
    by_contra! hn
    interval_cases b <;> omega
  have hqw : Witness q (2*x^2+y^2) := by
    have hco := Nat.coprime_two_left.mpr
      (show Odd ((2*x^2+y^2)/2) from Nat.odd_iff.mpr (by omega))
    have hw := hq.multiply hco.symm (by decide : 0 < 2)
    rwa [mul_comm _ 2,← he] at hw
  have hh : IsSquare (x^2-y^2) := by rw [← f.eq,Nat.add_sub_cancel_left]; exact IsSquare.sq _
  have aux {a : ℕ} (h : a.Prime) (ha : 3 < a) :=
    PythSupport.classes f.coprime f.lt.le (IsSquare.sq x) (IsSquare.sq y) hh h ha
  exact ⟨q,b,hqw,hb,hqm,hbm,(aux hq.1 hqm).2.1 hqw.2.1,(aux hb.1 hbm).2.2 hb.2.1⟩

/-- All the specified odd-valuation primes survive together in the squarefree part. -/
theorem Restricted.support (h : Restricted T (2^i*3^j) x y z) :
    ∃ (r s q b : ℕ) (P : Fin (j+1) → ℕ),
      Pair r s ∧ Image (2^i*3^j) r s x y z ∧ Aligned T r s ∧
      Witness q (2*x^2+y^2) ∧ Witness b (x^2+2*y^2) ∧
      T < q ∧ T < b ∧ (q%24=1 ∨ q%24=11) ∧ (b%24=1 ∨ b%24=19) ∧ q ≠ b ∧
      Function.Injective P ∧
      (∀ l, Witness (P l) (x^2+y^2) ∧ T < P l ∧ P l ≠ q ∧ P l ≠ b ∧
        orderOf (ratio r s (P l)) = 8*(2^i*3^l.val) ∧ 8*(2^i*3^l.val) ∣ P l-1) ∧
      2*q*b*(∏ l, P l) ∣ sf (F (x^2) (y^2)) := by
  obtain ⟨r,s,hs,g,ha⟩ := h.2
  have f := h.fam
  have hx := f.pos
  have hk : 0 < 2^i*3^j := by positivity
  obtain ⟨q,b,hq,hb,hqm,hbm,hqc,hbc⟩ := other_two f g.even
  obtain ⟨hab,hac,hd⟩ := PythSupport.disjoint f.coprime (dvd_pow f.three (by decide : 2 ≠ 0))
  have hqb := neq_of_coprime hq hb hd
  have hqF : Witness q (F (x^2) (y^2)) := by
    unfold F
    rw [mul_comm (x^2+y^2),mul_assoc]
    exact hq.multiply (hab.symm.mul_right hd) (by positivity)
  have hbF : Witness b (F (x^2) (y^2)) := by
    unfold F
    rw [mul_comm]
    exact hb.multiply (hac.symm.mul_right hd.symm) (by positivity)
  choose P hP using fun l : Fin (j+1) => orders hs i j l.val (by omega)
  have ho (l : Fin (j+1)) := (hP l).2
  have hin : Function.Injective P := by
    intro l m he
    have ht := ho l
    rw [he,ho m] at ht
    apply Fin.ext
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i)
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) ht.symm)
  have hw (l : Fin (j+1)) : Witness (P l) (x^2+y^2) := by rw [g.main.1]; exact (hP l).1
  have hwF (l : Fin (j+1)) : Witness (P l) (F (x^2) (y^2)) := by
    unfold F
    rw [mul_assoc]
    exact (hw l).multiply (hab.mul_right hac) (by positivity)
  have h₂ (l : Fin (j+1)) : P l ≠ 2 := by
    have := large_three hs hk (hw l).1 (hP l).1.2.1
    omega
  refine ⟨r,s,q,b,P,hs,g,ha,hq,hb,h.clean hq.1 (by omega) hqF.2.1,
    h.clean hb.1 (by omega) hbF.2.1,hqc,hbc,hqb,hin,?_,?_⟩
  · intro l
    have hm := order_divides hs hk (hP l).1
    rw [ho l] at hm
    exact ⟨hw l,h.clean (hw l).1 (h₂ l) (hwF l).2.1,neq_of_coprime (hw l) hq hab,
      neq_of_coprime (hw l) hb hac,ho l,hm⟩
  have h2 : Witness 2 (F (x^2) (y^2)) := by
    have hv := f.two_exact
    refine ⟨Nat.prime_two,?_,by rw [hv]; exact odd_one⟩
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hv
    omega
  have cp := (Nat.coprime_primes Nat.prime_two hq.1).mpr (by omega)
  have cp' := ((Nat.coprime_primes Nat.prime_two hb.1).mpr (by omega)).mul_left
    ((Nat.coprime_primes hq.1 hb.1).mpr hqb)
  have d₂q := cp.mul_dvd_of_dvd_of_dvd (h2.sf_dvd f.Fpos) (hqF.sf_dvd f.Fpos)
  have d₂qb := cp'.mul_dvd_of_dvd_of_dvd d₂q (hbF.sf_dvd f.Fpos)
  have dP := prod_primes P hin (fun l => (hw l).1) (fun l => (hwF l).sf_dvd f.Fpos) Finset.univ
  have cc : (∏ l, P l).Coprime (2*q*b) := by
    apply Nat.Coprime.prod_left
    intro l _
    exact (((Nat.coprime_primes (hw l).1 Nat.prime_two).mpr (h₂ l)).mul_right
      ((Nat.coprime_primes (hw l).1 hq.1).mpr (neq_of_coprime (hw l) hq hab))).mul_right
        ((Nat.coprime_primes (hw l).1 hb.1).mpr (neq_of_coprime (hw l) hb hac))
  exact cc.symm.mul_dvd_of_dvd_of_dvd d₂qb dP

end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.Restricted.clean
#print axioms TriangleArticle.Prescribed.other_two
#print axioms TriangleArticle.Prescribed.Restricted.support
