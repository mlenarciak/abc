import ABCHeight.Descent.Scale

/-!
# Transverse factors at arbitrary moment-curve nodes

All nodes, including z, may be indeterminates. The result holds as a
coefficientwise divisibility statement over every commutative ring.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {K R σ τ : Type*} [CommRing K] [CommRing R] [Fintype τ]

lemma centered (w : σ → ℕ) (V : (σ → R) → R) (z : R) (u a : τ → R)
    (ht : ∀ c d x, V (fun i => x i + increment z c d (w i)) = V x) :
    V (fun i => ∑ l, a l * (u l ^ w i - z ^ w i -
       (u l - z) * (w i : R) * z ^ (w i-1))) =
    V (fun i => ∑ l, a l * u l ^ w i) := by
  let c := -(∑ l, a l)
  let d := -(∑ l, a l * (u l-z))
  have he (n : ℕ) :
      ∑ l, a l * (u l ^ n - z ^ n - (u l - z) * (n : R) * z ^ (n-1)) =
      (∑ l, a l * u l ^ n) + increment z c d n := by
    simp only [c,d,increment,neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  exact ht _ _ _

def probe (w : σ → ℕ) (f : K →+* R) (z : R) (u : τ → R) : ZP σ K →+* MP τ R :=
  specialize (C.comp f) (C z) (fun i => ∑ l, X l * C (u l ^ w i))

lemma transverse (w : σ → ℕ) (V : (σ → MP τ R) → MP τ R)
    (z : R) (u : τ → R) (e : τ →₀ ℕ)
    (ht : ∀ a b x, V (fun i => x i + increment (C z) a b (w i)) = V x)
    (hr : ∀ (φ : MP τ R →+* MP τ R), φ.comp C = C →
      ∀ x, φ (V x) = V (fun i => φ (x i))) :
    (∏ l, (u l - z)^(2 * e l)) ∣ (V (fun i => ∑ l, X l * C (u l ^ w i))).coeff e := by
  choose v hv using fun l : τ => second_order (u l) z
  let φ := rescale (fun i => (u i-z)^2)
  have hc : φ.comp C = C := by ext; simp [φ,rescale]
  have he (n : ℕ) : φ (∑ l, X l * C (v l n)) =
      ∑ l, (X l : MP τ R) * ((C (u l)) ^ n - C z ^ n -
         (C (u l) - C z) * (n : MP τ R) * C z ^ (n-1)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := congrArg (C : R →+* MP τ R) (hv l n)
    simp only [map_sub,map_mul,map_natCast,map_pow] at h
    rw [h]
    simp [φ,rescale]
    ring
  let Q := V (fun i => ∑ l, X l * C (v l (w i)))
  have hQ : V (fun i => ∑ l, X l * C (u l ^ w i)) = φ Q := by
    unfold Q
    rw [hr φ hc]
    simp_rw [he]
    simpa only [map_pow] using (centered w V (C z) (fun l => C (u l)) X ht).symm
  rw [hQ,coeff_rescale,Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [pow_mul]
  exact dvd_mul_right _ _

/-- Each amplitude exponent costs twice that much vanishing at its node. -/
theorem transverse_factors (w : σ → ℕ) (P : MP σ K) (f : K →+* R)
    (z : R) (u : τ → R) (e : τ →₀ ℕ) :
    (∏ l, (u l - z)^(2 * e l)) ∣ (probe w f z u (peak w P)).coeff e := by
  refine transverse w (fun x => specialize (C.comp f) (C z) x (peak w P)) z u e ?_ ?_
  · exact fun a b x => peak_invariant w P _ _ a b x
  intro φ hc x
  rw [carry,← RingHom.comp_assoc,hc,show φ (C z) = C z from DFunLike.congr_fun hc z]

end ABCHeight.Descent.Tangent
