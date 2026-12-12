import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Subfield.Defs

/-!
Projective congruences, short representatives and the Kummer exponent identity.
The input to the arithmetic construction is a projective vector already
selected on the relevant primes.
-/

namespace TrinomialKummer

section Congruences
variable {ι : Type*}

private theorem choose_local {p b : ℕ} (hp : p.Prime) (hb : Nat.Coprime b p)
    {n A : ι → ℤ}
    (hline : ∃ t : (ZMod p)ˣ, ∀ i, (n i : ZMod p) = (t : ZMod p) * (A i : ZMod p)) :
    ∃ r : ℕ, Nat.Coprime r p ∧
        ∀ i, (n i : ZMod p) + (b : ZMod p) * r * (A i : ZMod p) = 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨t,ht⟩ := hline
  let z : (ZMod p)ˣ := -(ZMod.unitOfCoprime b hb)⁻¹ * t
  refine ⟨(z : ZMod p).val, (ZMod.isUnit_iff_coprime _ _).mp ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact z.isUnit
  · intro i
    have hz : (b : ZMod p) * (z : ZMod p) = -(t : ZMod p) := by
      rw [← ZMod.coe_unitOfCoprime b hb, ← Units.val_mul]
      have h : ZMod.unitOfCoprime b hb * z = -t := by
        unfold z
        rw [←mul_assoc, mul_neg, mul_inv_cancel, neg_mul, one_mul]
      rw [h]
      rfl
    rw [ht, ZMod.natCast_zmod_val, hz, neg_mul, add_neg_cancel]

private theorem global_dvd {j : ℕ} (hj : Squarefree j)
    {a : ℤ} (ha : ∀ p ∈ j.primeFactors, (a : ZMod p) = 0) : (j : ℤ) ∣ a := by
  rw [← Nat.prod_primeFactors_of_squarefree hj, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne).isCoprime
  · exact fun p hp => (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (ha p hp)
/-- The extra modulus M can be twice the product of the fixed support. -/
theorem choose_m {j b M : ℕ} (hj : Squarefree j) (hM : 1 < M)
    (hb : Nat.Coprime b j) (hc : Nat.Coprime j M) {n A : ι → ℤ}
    (hline : ∀ p ∈ j.primeFactors, ∃ t : (ZMod p)ˣ,
       ∀ i, (n i : ZMod p) = (t : ZMod p) * (A i : ZMod p)) :
    ∃ m : ℕ, 0 < m ∧ m < j*M ∧ Nat.Coprime m j ∧
       m ≡ 1 [MOD M] ∧ Nat.Coprime m M ∧
          ∀ i, (j : ℤ) ∣ n i + (b : ℤ) * m * A i := by
  have hp : ∀ p ∈ j.primeFactors,
      ∃ r : ℕ, Nat.Coprime r p ∧
        ∀ i, (n i : ZMod p) + (b : ZMod p) * r * (A i : ZMod p) = 0 := by
    intro p h
    exact choose_local (Nat.prime_of_mem_primeFactors h)
      (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_primeFactors h) hb) (hline p h)
  choose! r hrc hrr using hp
  have hn : ∀ p ∈ j.primeFactors, p ≠ 0 :=
    fun p h => (Nat.prime_of_mem_primeFactors h).ne_zero
  have hpair : (j.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p h q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  let t := Nat.chineseRemainderOfFinset r id j.primeFactors hn hpair
  let m := Nat.chineseRemainder hc t.val 1
  have hr : ∀ p ∈ j.primeFactors, m.val ≡ r p [MOD p] := by
    intro p h
    exact (Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors h) m.property.1).trans
      (t.property p h)
  refine ⟨m.val, ?_, Nat.chineseRemainder_lt_mul hc _ _ hj.ne_zero (by omega),
    ?_, m.property.2, ?_, ?_⟩
  · by_contra! h
    have hu := m.property.2.eq_of_lt_of_lt (by omega) hM
    omega
  · apply Nat.Coprime.symm
    conv => arg 1; rw [← Nat.prod_primeFactors_of_squarefree hj]
    apply Nat.coprime_prod_left_iff.mpr
    intro p h
    apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one, (hr p h).gcd_eq]
    exact (hrc p h).gcd_eq_one
  · rw [Nat.coprime_iff_gcd_eq_one, m.property.2.gcd_eq, Nat.gcd_one_left]
  · intro i
    apply global_dvd hj
    intro p h
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hr p h)]
    exact hrr p h i
/-- Adjust by Bézout and choose a representative modulo em/j. -/
theorem short_exponents {j e c m : ℕ} (hj : j ∣ e)
    (he : 0 < e) (hm : 0 < m) (hce : Nat.Coprime c e) (hcm : Nat.Coprime c m)
    {N : ℤ} (hN : (j : ℤ) ∣ N) :
    ∃ w r : ℤ, 0 ≤ w ∧ w < ((e*m/j : ℕ) : ℤ) ∧
                  N = ((j*c : ℕ) : ℤ)*w + ((e*m : ℕ) : ℤ)*r := by
  let d := e*m/j
  have hd : j*d = e*m := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hj m)
  have hd' : (0 : ℤ) < (d : ℤ) := by
    have hu : 0 < j*d := by rw [hd]; exact Nat.mul_pos he hm
    exact_mod_cast Nat.pos_of_mul_pos_left hu
  have hcop : Nat.Coprime c d :=
    Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_left hj m))
      (hce.mul_right hcm)
  obtain ⟨n,rfl⟩ := hN
  obtain ⟨u,v,huv⟩ := hcop.isCoprime
  refine ⟨u*n % d, v*n + (c : ℤ)*(u*n/d), Int.emod_nonneg _ hd'.ne',
      Int.emod_lt_of_pos _ hd', ?_⟩
  rw [← hd]
  push_cast
  linear_combination
    -(j : ℤ)*n*huv - (j : ℤ)*(c : ℤ)*Int.emod_add_mul_ediv (u*n) d
/-- Simultaneous solution of all signed exponent equations. The divisibility
c ∣ M^a expresses that the support of c is included in that of M. -/
theorem choose_exponents {j e c b M a : ℕ} (hj : Squarefree j)
    (hM : 1 < M) (hb : Nat.Coprime b j) (hc : Nat.Coprime j M)
    (hje : j ∣ e) (he : 0 < e) (hce : Nat.Coprime c e) (hs : c ∣ M^a)
    {n A : ι → ℤ}
    (hline : ∀ p ∈ j.primeFactors, ∃ t : (ZMod p)ˣ,
       ∀ i, (n i : ZMod p) = (t : ZMod p) * (A i : ZMod p)) :
    ∃ (m : ℕ) (w r : ι → ℤ), 0 < m ∧ m < j*M ∧ Nat.Coprime m (j*c) ∧
       m ≡ 1 [MOD M] ∧
       ∀ i, 0 ≤ w i ∧ w i < ((e*m/j : ℕ) : ℤ) ∧
        n i + (b : ℤ)*m*A i = ((j*c : ℕ) : ℤ)*w i + ((e*m : ℕ) : ℤ)*r i := by
  obtain ⟨m, hm, hml, hmj, hm1, hmM, hd⟩ := choose_m hj hM hb hc hline
  have hmc := Nat.Coprime.of_dvd_right hs (hmM.pow_right a)
  choose w r hw using fun i => short_exponents hje he hm hce hmc.symm (hd i)
  exact ⟨m,w,r,hm,hml,hmj.mul_right hmc,hm1,hw⟩

end Congruences
section Powers
variable {F : Type*} [Field F] {ι : Type*}

private theorem power_rearrange {p : F} (hp : p ≠ 0) {n A w r : ℤ} {b c e j m : ℕ}
    (hn : n + (b : ℤ)*m*A = ((j*c : ℕ) : ℤ)*w + ((e*m : ℕ) : ℤ)*r) :
    (p^n) * (p^A)^(b*m) = (p^w)^(j*c) * (p^r)^(e*m) := by
  rw [← zpow_natCast (p^A), ← zpow_natCast (p^w), ← zpow_natCast (p^r),
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hp, ← zpow_add₀ hp]
  congr 1
  push_cast at hn ⊢
  linear_combination hn
/-- The arithmetic branch relation. Here u=b/c, ξ^(jc)=ζ and the product
of the two sign powers is the requested sign. -/
theorem branch_power {p : ι → F} (s : Finset ι) (hp : ∀ i ∈ s, p i ≠ 0)
    {n A w r : ι → ℤ} {b c e j m : ℕ}
    (hn : ∀ i ∈ s, n i + (b : ℤ)*m*A i =
      ((j*c : ℕ) : ℤ)*w i + ((e*m : ℕ) : ℤ)*r i)
    {u θ ξ ζ ε ε₁ ε₂ x : F}
    (hu : u = (∏ i ∈ s, (p i)^(A i))⁻¹)
    (ht : θ^m = ε₁*ξ*(∏ i ∈ s, (p i)^(w i)))
    (hx : x = ε₂*(∏ i ∈ s, (p i)^(r i)))
    (hξ : ξ^(j*c) = ζ) (hε : ε₁^(j*c)*ε₂^(e*m) = ε) :
    (u^b * θ^(j*c) * x^e)^m = ε * ζ * ∏ i ∈ s, (p i)^(n i) := by
  have ha : (∏ i ∈ s, (p i)^(A i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i h => zpow_ne_zero _ (hp i h)
  have he : (∏ i ∈ s, (p i)^(n i)) * (∏ i ∈ s, (p i)^(A i))^(b*m) =
       (∏ i ∈ s, (p i)^(w i))^(j*c) * (∏ i ∈ s, (p i)^(r i))^(e*m) := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i h => power_rearrange (hp i h) (hn i h)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (j*c), pow_mul θ,
      ht, mul_pow, mul_pow, hξ, ← pow_mul x, hx, mul_pow, hu, inv_pow, ← hε]
  have hu' := pow_ne_zero (b*m) ha
  field_simp
  linear_combination -ε₁^(j*c)*ε₂^(e*m)*ζ*he
/-- Both signs are possible since jc and em cannot both be even. -/
theorem choose_signs (a b : ℕ) (ho : Odd a ∨ Odd b) {ε : F} (hε : ε = 1 ∨ ε = -1) :
    ∃ ε₁ ε₂ : F, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
                    ε₁^a * ε₂^b = ε := by
  rcases hε with rfl | rfl
  · exact ⟨1,1,Or.inl rfl,Or.inl rfl,by simp⟩
  rcases ho with h | h
  · exact ⟨-1,1,Or.inr rfl,Or.inl rfl,by rw [h.neg_one_pow,one_pow,mul_one]⟩
  · exact ⟨1,-1,Or.inl rfl,Or.inr rfl,by rw [h.neg_one_pow,one_pow,one_mul]⟩

theorem branch_power_all {Z ε ζ t : F} {m g : ℕ}
    (hZ : Z^m = ε*ζ*t) (hζ : ζ^g = 1)
    (hε : ε = 1 ∨ ε = -1) (hg : Odd g) :
    Z^(m*g) = ε * t^g := by
  rw [pow_mul, hZ, mul_pow, mul_pow, hζ, mul_one]
  rcases hε with rfl | rfl
  · rw [one_pow]
  · rw [hg.neg_one_pow]

/-- Recover any nonzero element once two coprime powers are known. -/
theorem mem_of_coprime_powers (L : Subfield F) {m n : ℕ} (hmn : Nat.Coprime m n)
    {t : F} (ht : t ≠ 0) (hm : t^m ∈ L) (hn : t^n ∈ L) : t ∈ L := by
  obtain ⟨u,v,h⟩ := hmn.isCoprime
  have H := L.mul_mem (L.zpow_mem hm u) (L.zpow_mem hn v)
  rw [← zpow_natCast t, ← zpow_natCast t, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ ht, mul_comm _ u, mul_comm _ v, h, zpow_one] at H
  exact H
/-- Z is in a subfield if and only if θ is. The rational factors are
collected into B, C and T. The arithmetic specialization takes k=jc. -/
theorem kummer_same_field (L : Subfield F) {m k a : ℕ}
    (hmk : Nat.Coprime m k) (hak : Nat.Coprime a k)
    {θ ξ Z B C T : F} (hθ : θ ≠ 0) (hξ : ξ ≠ 0)
    (hB : B ∈ L) (hC : C ∈ L) (hT : T ∈ L) (hB0 : B ≠ 0) (hT0 : T ≠ 0)
    (hZa : Z = θ^k * B) (hZm : Z^m = ξ^k * T)
    (hθm : θ^m = ξ * C) (hξa : ξ^a = 1) :
    Z ∈ L ↔ θ ∈ L := by
  constructor
  · intro h
    have hu : ξ^k ∈ L := by
      have hv := L.div_mem (L.pow_mem h m) hT
      rw [hZm, mul_div_cancel_right₀ _ hT0] at hv
      exact hv
    have hξL := mem_of_coprime_powers L hak hξ (by rw [hξa]; exact L.one_mem) hu
    apply mem_of_coprime_powers L hmk hθ
    · rw [hθm]
      exact L.mul_mem hξL hC
    · have hv := L.div_mem h hB
      rw [hZa, mul_div_cancel_right₀ _ hB0] at hv
      exact hv
  · intro h
    rw [hZa]
    exact L.mul_mem (L.pow_mem h _) hB

end Powers
end TrinomialKummer

#print axioms TrinomialKummer.choose_m
#print axioms TrinomialKummer.choose_exponents
#print axioms TrinomialKummer.branch_power
#print axioms TrinomialKummer.choose_signs
#print axioms TrinomialKummer.branch_power_all
#print axioms TrinomialKummer.kummer_same_field
