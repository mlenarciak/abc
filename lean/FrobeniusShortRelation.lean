import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.GeomSum

/-!
The independent Frobenius case of the primitive divisor argument.
A short relation on the two residue classes lifts to the same relation
on their images at any common prime-power depth of the n-th powers.
-/

namespace FrobeniusShortRelation

theorem short_pair (p n : ℕ) (hn : 0 < n) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ |u| ≤ (n.sqrt : ℤ) ∧ |v| ≤ (n.sqrt : ℤ) ∧
      (n : ℤ) ∣ u + p * v := by
  let code : Fin n.sqrt.succ × Fin n.sqrt.succ → Fin n :=
    fun z => ⟨(z.1.val + p * z.2.val) % n, Nat.mod_lt _ hn⟩
  have hc : Fintype.card (Fin n) <
       Fintype.card (Fin n.sqrt.succ × Fin n.sqrt.succ) := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using Nat.lt_succ_sqrt n
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  refine ⟨(y.1.val : ℤ) - x.1.val, (y.2.val : ℤ) - x.2.val, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact hxy (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rw [abs_le]
    have := x.1.isLt
    have := y.1.isLt
    omega
  · rw [abs_le]
    have := x.2.isLt
    have := y.2.isLt
    omega
  · have hm : x.1.val + p * x.2.val ≡ y.1.val + p * y.2.val [MOD n] :=
      congrArg Fin.val he
    rw [Nat.modEq_iff_dvd] at hm
    push_cast at hm
    convert hm using 1
    ring

variable {R : Type*} [CommRing R]

theorem principal_depth (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I)
    (x : R) (hx : x - 1 ∈ I) (a : ℕ) :
    x ^ (p ^ a) - 1 ∈ I ^ (a+1) := by
  induction a with
  | zero => simpa only [Nat.zero_add, pow_zero, pow_one] using hx
  | succ a ih =>
    have h1 : x ^ (p ^ a) - 1 ∈ I := Ideal.pow_le_self (by omega) ih
    have h2 : (Ideal.Quotient.mk I) (x ^ (p ^ a)) = 1 := by
      simpa only [map_one] using
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) (x ^ (p ^ a)) 1).2 h1
    have h3 : (∑ i ∈ Finset.range p, (x ^ (p ^ a)) ^ i) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [map_pow] at h2
      simp only [map_sum, map_pow, h2,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 hp
    rw [pow_succ p, pow_mul, ← mul_geom_sum, pow_succ I]
    exact Ideal.mul_mem_mul ih h3

def reduceUnit (I : Ideal R) : Rˣ →* (R ⧸ I)ˣ :=
  Units.map (Ideal.Quotient.mk I).toMonoidHom

theorem reduce_eq_one (I : Ideal R) (x : Rˣ) :
    reduceUnit I x = 1 ↔ (x : R) - 1 ∈ I := by
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_one]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

theorem lift_frobenius (I : Ideal R) (p n a : ℕ) (hp : (p : R) ∈ I)
    (hcop : n.Coprime p) (x y : Rˣ)
    (hF : reduceUnit I y = reduceUnit I x ^ p)
    (hx : reduceUnit (I^(a+1)) x ^ n = 1)
    (hy : reduceUnit (I^(a+1)) y ^ n = 1) :
    reduceUnit (I^(a+1)) y = reduceUnit (I^(a+1)) x ^ p := by
  let z := y / x ^ p
  have hz : reduceUnit I z = 1 := by
    unfold z
    rw [map_div, map_pow, div_eq_one, hF]
  have h1 : reduceUnit (I^(a+1)) z ^ (p ^ a) = 1 := by
    rw [← map_pow, reduce_eq_one, Units.val_pow_eq_pow_val]
    exact principal_depth I p hp z ((reduce_eq_one I z).mp hz) a
  have h2 : reduceUnit (I^(a+1)) z ^ n = 1 := by
    unfold z
    rw [map_div, map_pow, div_pow, hy, ← pow_mul, Nat.mul_comm p n, pow_mul,
      hx, one_pow, div_one]
  have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1)
  rw [(hcop.pow_right a).gcd_eq_one] at h3
  have h4 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h3)
  unfold z at h4
  rwa [map_div, map_pow, div_eq_one] at h4

theorem short_relation (I : Ideal R) (p n a : ℕ) (hp : (p : R) ∈ I)
    (hn : 0 < n) (hcop : n.Coprime p) (x y : Rˣ)
    (hF : reduceUnit I y = reduceUnit I x ^ p)
    (hx : reduceUnit (I^(a+1)) x ^ n = 1)
    (hy : reduceUnit (I^(a+1)) y ^ n = 1)
    (hind : ∀ u v : ℤ, x ^ u * y ^ v = 1 → u = 0 ∧ v = 0) :
    ∃ u v : ℤ, |u| ≤ (n.sqrt : ℤ) ∧ |v| ≤ (n.sqrt : ℤ) ∧
      x ^ u * y ^ v ≠ 1 ∧ reduceUnit (I^(a+1)) (x ^ u * y ^ v) = 1 := by
  obtain ⟨u, v, hne, hu, hv, hd⟩ := short_pair p n hn
  refine ⟨u, v, hu, hv,?_,?_⟩
  · intro h
    exact hne.elim (fun h₀ => h₀ (hind u v h).1) (fun h₀ => h₀ (hind u v h).2)
  · obtain ⟨m,hm⟩ := hd
    rw [map_mul, map_zpow, map_zpow, lift_frobenius I p n a hp hcop x y hF hx hy,
      ← zpow_natCast _ p, ← zpow_mul, ← zpow_add, hm, zpow_mul, zpow_natCast, hx, one_zpow]

end FrobeniusShortRelation

#print axioms FrobeniusShortRelation.short_pair
#print axioms FrobeniusShortRelation.principal_depth
#print axioms FrobeniusShortRelation.reduce_eq_one
#print axioms FrobeniusShortRelation.lift_frobenius
#print axioms FrobeniusShortRelation.short_relation
