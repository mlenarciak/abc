import TriangleComparisons
import SharpTriangle
import PythSupport
import QuadraticWitness
import PowerWitness

/-!
# Radical identity and the three residue classes

The exact six-factor product in SharpTriangle gives equation (3.7)
directly. The final result locates three distinct primes in the
squarefree part and excludes them from the original Pythagorean triple.
-/

namespace TriangleArticle
open TriangleKernel (F)
open UniqueFactorizationMonoid
open SharpTriangle (P M W d)
open Carrier (L a b full)

variable {m n X Y Z p : ℕ}

private theorem rad_coprime {a b : ℕ} (h : a.Coprime b) :
    radical (a*b) = radical a * radical b :=
  radical_mul (Nat.coprime_iff_isRelPrime.mp h)

/-- When 3 divides v=n, the first three factors and the last three
factors are each pairwise coprime. -/
theorem split_product (hc : m.Coprime n) (h3 : 3 ∣ n) :
    P m n = radical ((m+n)*n*m) * radical (F (m+n) n) := by
  have hc' : (m+n).Coprime n := Nat.coprime_add_self_left.mpr hc
  obtain ⟨h12,h13,h23⟩ := PythSupport.disjoint hc' h3
  unfold F
  rw [rad_coprime (h13.mul_left h23),rad_coprime h12,
    rad_coprime ((Nat.coprime_self_add_left.mpr hc.symm).mul_left hc.symm),
    rad_coprime hc']
  simp [P,L,a,b,Fin.prod_univ_succ]
  ring_nf

theorem split_exact (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (h3 : 3 ∣ n) :
    2 * radical (full m n) = radical ((m+n)*n*m) * radical (F (m+n) n) := by
  have hm3 : ¬3 ∣ m := fun e => Nat.not_coprime_of_dvd_of_dvd Nat.prime_three.one_lt e h3 hc
  rw [← split_product hc h3, SharpTriangle.exact_product hm hn hc, SharpTriangle.divisor hc,
    if_neg hm3, SharpTriangle.normalized_radical hm hn hc]
  simp

/-- Equation (3.7) with its factor of two cleared. -/
theorem Family.radical_exact (f : Family X Y Z) :
    2 * radical (Triangle.S (X^2) (Y^2) * Triangle.T (X^2) (Y^2) * H X Y) =
      R X Y Z * radical (F (X^2) (Y^2)) := by
  have he : Z^2 + Y^2 = X^2 := (Nat.add_comm ..).trans f.eq
  have hp := split_exact (pow_pos f.hz 2) (pow_pos f.hy 2) (f.cop.symm.pow 2 2)
    (dvd_pow f.three (by decide : 2≠0))
  have hs : full (Z^2) (Y^2) = (X*Y*Z)^2 * F (X^2) (Y^2) := by
    rw [← he]
    simp only [mul_pow,← he]
    simp [F,full,L,a,b,Fin.prod_univ_succ]
    ring
  rw [he,hs,← mul_pow,← mul_pow,radical_pow _ (by decide : 2≠0)] at hp
  rw [f.product_eq]
  exact hp


theorem Family.Fpos (f : Family X Y Z) : 0 < F (X^2) (Y^2) := by
  have := f.pos
  unfold F
  positivity

theorem Family.no_overlap (f : Family X Y Z) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : p ∣ F (X^2) (Y^2)) : ¬p ∣ X*Y*Z := by
  intro h
  have h0 : X*Y*Z ≠ 0 := (Nat.mul_pos (Nat.mul_pos f.pos f.hy) f.hz).ne'
  have h1 := (dvd_radical_iff_of_irreducible hp.prime.irreducible h0).mpr h
  have h2 := (dvd_radical_iff_of_irreducible hp.prime.irreducible f.Fpos.ne').mpr hf
  have h3 := Nat.mul_dvd_mul h1 h2
  change p*p ∣ R X Y Z * radical (F (X^2) (Y^2)) at h3
  rw [← f.radical_exact] at h3
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2
  exact Nat.squarefree_iff_prime_squarefree.mp squarefree_radical p hp
    ((hc.mul_left hc).dvd_of_dvd_mul_left h3)

private theorem odd_product {a b : ℕ} (h : a.Coprime b) (hb : 0 < b)
    (hp : p ∈ a.primeFactors) (ho : Odd (a.factorization p)) :
    Odd ((a*b).factorization p) := by
  obtain ⟨hp',hd,ha⟩ := Nat.mem_primeFactors.mp hp
  have hnd : ¬p ∣ b := fun he => Nat.not_coprime_of_dvd_of_dvd hp'.one_lt hd he h
  rwa [Nat.factorization_mul ha hb.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,
    add_zero]

private theorem odd_in_sf {a : ℕ} (ha : 0 < a)
    (ho : Odd (a.factorization p)) : p ∣ FreshFactor.sf a := by
  obtain ⟨k,hk⟩ := ho
  have hval := TriangleKernel.parity ha p
  by_contra hn
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at hval
  omega

private theorem hyp_odd (f : Family X Y Z) : ¬2 ∣ X := by
  intro he
  have h4 : 4 ∣ Y^2+Z^2 := by rw [f.eq,pow_two]; exact Nat.mul_dvd_mul he he
  have aux : ∀ i j : ZMod 4, i^2+j^2=0 → 2*i=0 ∧ 2*j=0 := by decide
  have h := (ZMod.natCast_eq_zero_iff ..).mpr h4
  push_cast at h
  obtain ⟨hi,hj⟩ := aux _ _ h
  have hy : 4 ∣ 2*Y := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hi)
  have hz : 4 ∣ 2*Z := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hj)
  exact Nat.not_coprime_of_dvd_of_dvd Nat.prime_two.one_lt
    (by omega : 2 ∣ Y) (by omega : 2 ∣ Z) f.cop

/-- The factor 2 has valuation exactly one for both choices of the odd leg. -/
theorem Family.two_exact (f : Family X Y Z) :
    (F (X^2) (Y^2)).factorization 2 = 1 := by
  have hnx : (2:ZMod 4)*(X:ZMod 4) ≠ 0 := by
    intro he
    have hh : 4 ∣ 2*X := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact he)
    exact hyp_odd f (by omega)
  have aux : ∀ i j : ZMod 4, 2*i ≠ 0 →
      (i^2+j^2)*(2*i^2+j^2)*(i^2+2*j^2)=2 := by decide
  have he : (F (X^2) (Y^2):ZMod 4) = 2 := by
    unfold F
    push_cast
    exact aux _ _ hnx
  have hf : ¬4 ∣ F (X^2) (Y^2) := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr h
    rw [he] at hz
    exact (by decide : (2:ZMod 4) ≠ 0) hz
  have he2 : 4 ∣ 2*F (X^2) (Y^2) := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_mul,he]
    decide
  have hlo := Nat.prime_two.factorization_pos_of_dvd f.Fpos.ne' (by omega)
  have hhi : ¬2 ≤ (F (X^2) (Y^2)).factorization 2 :=
    fun h => hf ((Nat.prime_two.pow_dvd_iff_le_factorization f.Fpos.ne').mpr h)
  omega

/-- For odd Y, the three odd witnesses survive in sf(F) and are
jointly coprime to the original Pythagorean triple. -/
theorem Family.odd_support (f : Family X Y Z) (hy : Odd Y) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p%24=17 ∧ q%24=11 ∧ r%24=19 ∧
      2*p*q*r ∣ FreshFactor.sf (F (X^2) (Y^2)) ∧ (p*q*r).Coprime (X*Y*Z) := by
  have h3 := dvd_pow f.three (by decide : 2 ≠ 0)
  have hyy : Y^2 % 2 = 1 := Nat.odd_iff.mp hy.pow
  have hs : IsSquare (X^2 - Y^2) :=
    ⟨Z,by rw [← f.eq,Nat.add_sub_cancel_left,pow_two Z]⟩
  obtain ⟨⟨p,hp,hpc,hpo⟩,⟨q,hq,hqc,hqo⟩,⟨r,hr,hrc,hro⟩⟩ :=
    PythSupport.odd_primes f.coprime f.lt h3 hyy
      ⟨X,pow_two _⟩ ⟨Y,pow_two _⟩ hs
  obtain ⟨hab,hac,hbc⟩ := PythSupport.disjoint f.coprime h3
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hqp := (Nat.mem_primeFactors.mp hq).1
  have hrp := (Nat.mem_primeFactors.mp hr).1
  have hx := f.pos
  have hpF : Odd ((F (X^2) (Y^2)).factorization p) := by
    unfold F
    rw [mul_assoc]
    exact odd_product (hab.mul_right hac) (by positivity) hp hpo
  have hqF : Odd ((F (X^2) (Y^2)).factorization q) := by
    unfold F
    rw [mul_comm (X^2+Y^2),mul_assoc]
    exact odd_product (hab.symm.mul_right hbc) (by positivity) hq hqo
  have hrF : Odd ((F (X^2) (Y^2)).factorization r) := by
    unfold F
    rw [mul_comm]
    exact odd_product (hac.symm.mul_right hbc.symm) (by positivity) hr hro
  have h2 : 2 ∣ FreshFactor.sf (F (X^2) (Y^2)) :=
    odd_in_sf (p := 2) f.Fpos (by rw [f.two_exact]; exact odd_one)
  have cp {i j : ℕ} (hi : i.Prime) (hj : j.Prime) (e : i ≠ j) : i.Coprime j :=
    hi.coprime_iff_not_dvd.mpr fun h => ((Nat.dvd_prime hj).mp h).elim hi.ne_one e
  have h2p := (cp Nat.prime_two hpp (by omega)).mul_dvd_of_dvd_of_dvd
    h2 (odd_in_sf f.Fpos hpF)
  have h2pq := ((cp Nat.prime_two hqp (by omega)).mul_left
    (cp hpp hqp (by omega))).mul_dvd_of_dvd_of_dvd h2p (odd_in_sf f.Fpos hqF)
  have hall := (((cp Nat.prime_two hrp (by omega)).mul_left (cp hpp hrp (by omega))).mul_left
    (cp hqp hrp (by omega))).mul_dvd_of_dvd_of_dvd h2pq (odd_in_sf f.Fpos hrF)
  refine ⟨p,q,r,hpp,hqp,hrp,hpc,hqc,hrc,hall,?_⟩
  have fresh {i : ℕ} (h : i.Prime) (h2 : i≠2) (ho : Odd ((F (X^2) (Y^2)).factorization i)) :
      i.Coprime (X*Y*Z) := by
    apply h.coprime_iff_not_dvd.mpr
    apply f.no_overlap h h2
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at ho
    exact (by simp : ¬Odd (0:ℕ)) ho
  exact ((fresh hpp (by omega) hpF).mul_left (fresh hqp (by omega) hqF)).mul_left
    (fresh hrp (by omega) hrF)

theorem Family.odd_lower_bound (f : Family X Y Z) (hy : Odd Y) :
    7106 ≤ FreshFactor.sf (F (X^2) (Y^2)) := by
  obtain ⟨p,q,r,_,_,_,hp,hq,hr,hd,_⟩ := f.odd_support hy
  have hs : 0 < FreshFactor.sf (F (X^2) (Y^2)) := by
    have h := f.Fpos
    rw [← TriangleKernel.decompose (F (X^2) (Y^2))] at h
    exact Nat.pos_of_mul_pos_left h
  have h1 : 17 ≤ p := by omega
  have h2 : 11 ≤ q := by omega
  have h3 : 19 ≤ r := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2) h3).trans
    (Nat.le_of_dvd hs hd)

end TriangleArticle
#print axioms TriangleArticle.Family.radical_exact
#print axioms TriangleArticle.Family.no_overlap
#print axioms TriangleArticle.Family.two_exact
#print axioms TriangleArticle.Family.odd_support
#print axioms TriangleArticle.Family.odd_lower_bound
