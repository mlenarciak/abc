import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Rational binomials in the benchmark torus

The two factors over the 13-adic field have parameters with valuation coprime
to the exponent. Taking the norm of a root shows that each factor is
irreducible. A proper monic rational factor would equal one local factor after
extending scalars, so its constant term would square to a negative rational number.
-/

namespace BenchmarkTorusBinomial

open Polynomial

private instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem local_sqrt_neg_one : ∃ i : ℚ_[13], i ^ 2 = -1 := by
  let f : ℤ[X] := X ^ 2 + 1
  have hn : ‖(26 : ℤ_[13])‖ < 1 := PadicInt.norm_natCast_lt_one_iff.mpr (by decide)
  have hu : ‖(10 : ℤ_[13])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hf : ‖aeval (5 : ℤ_[13]) f‖ < ‖aeval (5 : ℤ_[13]) f.derivative‖ ^ 2 := by
    have hder : aeval (5 : ℤ_[13]) f.derivative = 10 := by
      simp [f, derivative_pow, map_ofNat]
      norm_num
    have hvalue : aeval (5 : ℤ_[13]) f = 26 := by norm_num [f]
    simpa only [hder, hvalue, hu, one_pow] using hn
  obtain ⟨i, hi, _⟩ := hensels_lemma hf
  have h : i ^ 2 = -1 := by
    simpa [f, ← eq_neg_iff_add_eq_zero] using hi
  exact ⟨(i : ℚ_[13]), by simpa using congrArg (fun z : ℤ_[13] ↦ (z : ℚ_[13])) h⟩

/-- A binomial over the 13-adic field is irreducible when the constant parameter
has valuation coprime to the exponent. We use the norm identity from Mathlib’s
`X_pow_sub_C_irreducible_of_prime` to show that the exponent divides the
degree of every irreducible factor. -/
theorem local_binomial {d : ℕ} (hd : 0 < d) {c : ℚ_[13]} (hc : IsCoprime (d : ℤ) c.valuation) :
    Irreducible (X ^ d - C c) := by
  let F := X ^ d - C c
  have hF : F ≠ 0 := X_pow_sub_C_ne_zero hd c
  have hu : ¬ IsUnit F := by
    rw [isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hd, Nat.cast_eq_zero]
    exact hd.ne'
  obtain ⟨g, hg, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
  have hval : (Algebra.norm ℚ_[13] (AdjoinRoot.root g)) ^ d = c ^ g.natDegree := by
    have hh := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdiv (AdjoinRoot.eval₂_root g)
    change eval₂ _ _ (X ^ d - C c) = 0 at hh
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at hh
    rw [← map_pow, hh, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim hg.ne_zero]
  have hv := congrArg Padic.valuation hval
  simp only [Padic.valuation_pow] at hv
  have hz : (d : ℤ) ∣ g.natDegree := hc.dvd_of_dvd_mul_right ⟨_, hv.symm⟩
  have hnat : d ∣ g.natDegree := by exact_mod_cast hz
  have hge := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg)) hnat
  apply (associated_of_dvd_of_natDegree_le hdiv hF _).irreducible hg
  simpa only [F, natDegree_X_pow_sub_C] using hge

private theorem rational_factor {d : ℕ} (hd : 0 < d) {c : ℚ} (hc : c ≠ 0)
    {i : ℚ_[13]} (hi : i ^ 2 = -1) (g : ℚ[X]) :
    g.map (algebraMap ℚ ℚ_[13]) ≠ X ^ d - C ((c : ℚ_[13]) * i) := by
  intro he
  have he' := congrArg (fun f : ℚ_[13][X] ↦ f.eval 0) he
  simp only [eval_map, eval_sub, eval_pow, eval_X, zero_pow hd.ne', eval_C,
    zero_sub] at he'
  have he'' : ((g.coeff 0 : ℚ) : ℚ_[13]) = -((c : ℚ_[13]) * i) := by
    simpa using he'
  have he2 := congrArg (fun z : ℚ_[13] ↦ z ^ 2) he''
  have he3 : ((g.coeff 0 : ℚ) : ℚ_[13]) ^ 2 = -(c : ℚ_[13]) ^ 2 := by
    simpa only [even_two.neg_pow, mul_pow, hi, mul_neg_one] using he2
  have hrat : (g.coeff 0) ^ 2 = -c ^ 2 := by exact_mod_cast he3
  nlinarith [sq_nonneg (g.coeff 0), sq_pos_of_ne_zero hc]

private theorem complementary_factor {k K : Type*} [Field k] [Field K] (φ : k →+* K)
    {L M : K[X]} (hL : L.Monic) (hM : Irreducible M)
    (hdesc : ∀ g : k[X], g.map φ ≠ L)
    {g h : k[X]} (hg : g.Monic) (hh : h.Monic)
    (hf : L * M = g.map φ * h.map φ) (hdiv : L ∣ g.map φ) : h = 1 := by
  obtain ⟨z, hz⟩ := hdiv
  have hm : M = z * h.map φ := mul_left_cancel₀ hL.ne_zero (by rwa [← mul_assoc, ← hz])
  obtain hunit | hunit := hM.2 hm
  · have hprod : (L * z).Monic := hz ▸ hg.map φ
    have hmon : z.Monic := hL.of_mul_monic_left hprod
    exact (hdesc g (by simpa [hmon.eq_one_of_isUnit hunit] using hz)).elim
  · apply map_injective φ φ.injective
    simpa only [Polynomial.map_one] using (hh.map φ).eq_one_of_isUnit hunit

/-- Rational irreducibility for every exponent and every nonzero parameter whose 13-adic
valuation is coprime to the exponent. -/
theorem irreducible_of_coprime_valuation {d : ℕ} (hd : 0 < d) {c : ℚ} (hc0 : c ≠ 0)
    (hc : IsCoprime (d : ℤ) (padicValRat 13 c)) :
    Irreducible ((X : ℚ[X]) ^ (2 * d) + C (c ^ 2)) := by
  obtain ⟨i, hi⟩ := local_sqrt_neg_one
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hi' : (-i) ^ 2 = -1 := by simpa only [even_two.neg_pow] using hi
  have hval (j : ℚ_[13]) (hj0 : j ≠ 0) (hj : j ^ 2 = -1) :
      ((c : ℚ_[13]) * j).valuation = padicValRat 13 c := by
    have hv := congrArg Padic.valuation hj
    have hn : (-1 : ℚ_[13]).valuation = 0 := by
      have h := Padic.valuation_ratCast (p := 13) (-1)
      simpa using h
    rw [Padic.valuation_pow, hn] at hv
    have hcv : (c : ℚ_[13]) ≠ 0 := by exact_mod_cast hc0
    rw [Padic.valuation_mul hcv hj0, Padic.valuation_ratCast]
    omega
  let L : ℚ_[13][X] := X ^ d - C ((c : ℚ_[13]) * i)
  let M : ℚ_[13][X] := X ^ d - C ((c : ℚ_[13]) * -i)
  let φ := algebraMap ℚ ℚ_[13]
  let F : ℚ[X] := X ^ (2 * d) + C (c ^ 2)
  have hL : Irreducible L := local_binomial hd ((hval _ hi0 hi).symm ▸ hc)
  have hM : Irreducible M := local_binomial hd ((hval _ (neg_ne_zero.mpr hi0) hi').symm ▸ hc)
  have hf : F.map φ = L * M := by
    dsimp only [F, φ, L, M]
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, pow_mul', sq]
    simp only [map_mul, map_neg, sq]
    have hi2 : (C i : ℚ_[13][X]) * C i = -1 := by
      simpa [sq] using congrArg (C : ℚ_[13] →+* ℚ_[13][X]) hi
    change (X ^ d * X ^ d + C (c : ℚ_[13]) * C (c : ℚ_[13])) = _
    linear_combination C (c : ℚ_[13]) ^ 2 * hi2
  have heq : F = X ^ (2 * d) - C (-(c ^ 2)) := by simp [F]
  change Irreducible F
  apply (irreducible_of_monic (heq ▸ monic_X_pow_sub_C _ (by positivity)) ?_).2
  · intro g h hg hh hgh
    have fact : L * M = g.map φ * h.map φ := by rw [← hf, ← hgh, Polynomial.map_mul]
    have hdivprod : L ∣ g.map φ * h.map φ := fact ▸ dvd_mul_right _ _
    have hl := hL.prime.dvd_or_dvd hdivprod
    have hmon : L.Monic := monic_X_pow_sub_C _ hd.ne'
    rcases hl with hdiv | hdiv
    · exact Or.inr (complementary_factor φ hmon hM (rational_factor hd hc0 hi) hg hh fact hdiv)
    · exact Or.inl (complementary_factor φ hmon hM (rational_factor hd hc0 hi) hh hg
        (by rwa [mul_comm (h.map φ)]) hdiv)
  · intro h
    have := congrArg natDegree h
    rw [heq, natDegree_X_pow_sub_C, natDegree_one] at this
    omega

private theorem benchmark_parameter {d : ℕ} {a : ℚ} (ha : a ≠ 0)
    (hdiv : (d : ℤ) ∣ padicValRat 13 a) : IsCoprime (d : ℤ) (padicValRat 13 (13 * a)) := by
  obtain ⟨k, hk⟩ := hdiv
  have hp : padicValRat 13 (13 : ℚ) = 1 := padicValRat.self (by decide)
  rw [padicValRat.mul (by norm_num) ha, hp, hk]
  exact ⟨-k, 1, by ring⟩

/-- Note 49's reciprocal polynomial. The integral divisibility hypothesis
allows positive, zero, and negative valuations of the rational parameter. -/
theorem reciprocal_irreducible {d : ℕ} (hd : 0 < d) {a : ℚ} (ha : a ≠ 0)
    (hdiv : (d : ℤ) ∣ padicValRat 13 a) :
    Irreducible ((X : ℚ[X]) ^ (2 * d) + C ((13 * a) ^ 2)) :=
  irreducible_of_coprime_valuation hd (mul_ne_zero (by norm_num) ha) (benchmark_parameter ha hdiv)

/-- The univariate polynomial in the primitive torus coordinate of Note 49. -/
theorem torus_irreducible {d : ℕ} (hd : 0 < d) {a : ℚ} (ha : a ≠ 0)
    (hdiv : (d : ℤ) ∣ padicValRat 13 a) :
    Irreducible (1 + C ((13 * a) ^ 2) * (X : ℚ[X]) ^ (2 * d)) := by
  let c : ℚ := 13 * a
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) ha
  have hv : IsCoprime (d : ℤ) (padicValRat 13 c⁻¹) := by
    rw [padicValRat.inv]
    exact (benchmark_parameter ha hdiv).neg_right
  have hirr := irreducible_of_coprime_valuation hd (inv_ne_zero hc) hv
  have hu : IsUnit (C (c ^ 2) : ℚ[X]) := (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hc)).map C
  have hm := (irreducible_mul_isUnit hu).2 hirr
  have hprod : (X ^ (2 * d) + C (c⁻¹ ^ 2)) * C (c ^ 2) = 1 + C (c ^ 2) * X ^ (2 * d) := by
    rw [add_mul, ← C_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, C_1]
    ring
  exact hprod ▸ hm

end BenchmarkTorusBinomial

#print axioms BenchmarkTorusBinomial.local_binomial
#print axioms BenchmarkTorusBinomial.irreducible_of_coprime_valuation
#print axioms BenchmarkTorusBinomial.reciprocal_irreducible
#print axioms BenchmarkTorusBinomial.torus_irreducible
