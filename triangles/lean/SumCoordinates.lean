import CountingTools
import TriangleKernel

/-!
# Coprime sums and their square parts

For each m let L=m/rad(m), R=rad(L), D=sf(m). Then L R divides m
and R² D ≤ m. Applied to the three entries of a+b=c ≤ H this shows
that either the product of the R's or the product of the D's is ≤ H.
-/

namespace TriangleCount

open UniqueFactorizationMonoid
open FreshFactor (sf)
open TriangleKernel (root)

abbrev Pair := ℕ × ℕ
abbrev A (z : Pair) : ℕ := z.1
abbrev B (z : Pair) : ℕ := z.2
def C (z : Pair) := A z+B z

structure Valid (H : ℕ) (z : Pair) : Prop where
  pos : 0 < A z
  le : A z ≤ B z
  cop : (A z).Coprime (B z)
  bound : C z ≤ H

variable {H K a b n : ℕ} {u v : Pair}

theorem Valid.bpos (h : Valid H u) : 0 < B u := lt_of_lt_of_le h.pos h.le

theorem Valid.cpos (h : Valid H u) : 0 < C u := Nat.add_pos_left h.pos _

theorem Valid.left (h : Valid H u) : (A u).Coprime (C u) :=
  Nat.coprime_self_add_right.mpr h.cop

theorem Valid.right (h : Valid H u) : (B u).Coprime (C u) :=
  Nat.coprime_add_self_right.mpr h.cop.symm

theorem Valid.aH (h : Valid H u) : A u ≤ H := (Nat.le_add_right ..).trans h.bound
theorem Valid.bH (h : Valid H u) : B u ≤ H := (Nat.le_add_left ..).trans h.bound

theorem Valid.distinct (hu : Valid H u) (hv : Valid H v) (hne : u ≠ v) :
    A u*C v ≠ A v*C u := by
  intro he
  have ha : A u ∣ A v := hu.left.dvd_of_dvd_mul_right (he ▸ dvd_mul_right ..)
  have hb : A v ∣ A u := hv.left.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right ..)
  have hh := Nat.dvd_antisymm ha hb
  rw [← hh] at he
  have hc := Nat.eq_of_mul_eq_mul_left hu.pos he
  apply hne
  apply Prod.ext hh
  unfold C at hc
  rw [hh] at hc
  exact Nat.add_left_cancel hc.symm

noncomputable section

def excess (n : ℕ) := n / radical n
def rho (n : ℕ) := radical (excess n)
def active (n : ℕ) := excess n * rho n
def triple (g : ℕ → ℕ) (z : Pair) := g (A z)*g (B z)*g (C z)
def key (g : ℕ → ℕ) (z : Pair) := (g (A z),g (B z),g (C z))
def product (z : Pair) := A z * B z * C z

theorem excess_eq (n : ℕ) : radical n * excess n = n := Nat.mul_div_cancel' radical_dvd_self

theorem excess_pos (hn : 0 < n) : 0 < excess n :=
  Nat.pos_of_mul_pos_left (show 0 < radical n*excess n by rwa [excess_eq])

theorem excess_dvd (n : ℕ) : excess n ∣ n := Nat.div_dvd_of_dvd radical_dvd_self

theorem active_dvd (hn : 0 < n) : active n ∣ n := by
  have hr : rho n ∣ radical n := radical_dvd_radical (excess_dvd n) hn.ne'
  unfold active
  convert Nat.mul_dvd_mul (dvd_refl (excess n)) hr using 1
  rw [mul_comm,excess_eq]

theorem sf_pos (n : ℕ) : 0 < sf n := by
  obtain ⟨_,_,h⟩ := TriangleKernel.representation n
  exact Nat.pos_of_ne_zero h.ne_zero

theorem root_pos (hn : 0 < n) : 0 < root n := by
  have h : 0 < root n ^ 2*sf n := by rwa [TriangleKernel.decompose]
  exact Nat.pos_of_ne_zero (by intro h0; rw [h0] at h; simp at h)

theorem support_bound {m n : ℕ} (hm : Squarefree m) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) : m ∣ n := by
  apply (Nat.factorization_le_iff_dvd hm.ne_zero hn.ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ m
    · exact (hm.natFactorization_le_one _).trans (hp.factorization_pos_of_dvd hn.ne' (h p hp hd))
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

theorem rho_root (hn : 0 < n) : rho n ∣ root n := by
  apply support_bound squarefree_radical (root_pos hn)
  intro p hp h
  have hd : p ∣ excess n := h.trans radical_dvd_self
  have h₂ : p^2 ∣ n := by
    rw [sq]
    exact (Nat.mul_dvd_mul hd h).trans (active_dvd hn)
  by_contra ht
  rw [← TriangleKernel.decompose n] at h₂
  have hs := ((hp.coprime_iff_not_dvd.mpr ht).pow 2 2).dvd_of_dvd_mul_left h₂
  obtain ⟨_,_,hfree⟩ := TriangleKernel.representation n
  have he := Nat.isUnit_iff.mp (hfree p (by rw [← sq]; exact hs))
  exact hp.ne_one he

end

noncomputable section

theorem triple_pos {g : ℕ → ℕ} (h : Valid H u) (hp : ∀ {i}, 0 < i → 0 < g i) :
    0 < triple g u :=
  Nat.mul_pos (Nat.mul_pos (hp h.pos) (hp h.bpos)) (hp h.cpos)

theorem triple_factors (g : ℕ → ℕ) (u : Pair) :
    g (A u) ∣ triple g u ∧ g (B u) ∣ triple g u ∧ g (C u) ∣ triple g u :=
  ⟨dvd_mul_of_dvd_left (dvd_mul_right ..) _,dvd_mul_of_dvd_left (dvd_mul_left ..) _,
    dvd_mul_left ..⟩

theorem Valid.excess_eq (h : Valid H u) : radical (product u)*triple excess u = product u := by
  have hc := (h.left.mul_left h.right)
  unfold product triple
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp hc),
    radical_mul (Nat.coprime_iff_isRelPrime.mp h.cop)]
  calc
    _ = (radical (A u)*excess (A u))*(radical (B u)*excess (B u))*
        (radical (C u)*excess (C u)) := by ring
    _ = _ := by simp only [TriangleCount.excess_eq]

theorem Valid.dichotomy (h : Valid H u) : triple rho u ≤ H ∨ triple sf u ≤ H := by
  have hf : triple rho u ∣ triple root u :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (rho_root h.pos) (rho_root h.bpos)) (rho_root h.cpos)
  have he : triple root u ^ 2 * triple sf u = product u := by
    unfold triple product
    rw [mul_pow,mul_pow]
    conv_rhs =>
      rw [← TriangleKernel.decompose (A u),← TriangleKernel.decompose (B u),
        ← TriangleKernel.decompose (C u)]
    ring
  have hh : product u ≤ H^3 := by
    unfold product
    rw [show H^3=H*H*H by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul h.aH h.bH) h.bound
  have hr := Nat.le_of_dvd (triple_pos h root_pos) hf
  by_contra! hno
  have hs : H^3 < triple root u ^ 2 * triple sf u := by
    rw [show H^3=H^2*H by ring]
    have he' := lt_of_lt_of_le hno.1 hr
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he'.le 2))
      (Nat.mul_lt_mul_of_pos_left hno.2 (pow_pos (lt_of_le_of_lt (Nat.zero_le _) he') _))
  rw [he] at hs
  exact hs.not_ge hh

end

end TriangleCount

#print axioms TriangleCount.Valid.distinct
#print axioms TriangleCount.support_bound
#print axioms TriangleCount.active_dvd
#print axioms TriangleCount.rho_root
#print axioms TriangleCount.Valid.excess_eq
#print axioms TriangleCount.Valid.dichotomy
