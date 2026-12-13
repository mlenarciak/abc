import PrimitiveProgressions

/-!
Selected finite steps of the proof for primes with prescribed residue order.
The interpolation theorem and the estimates on heights are written inputs.
-/
namespace PrimeSumset
open Finset PrimitiveProgressions

def triples (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ (S ×ˢ S)).image (fun x => x.1+x.2.1+x.2.2)

theorem triples_card (a q N : ℕ) :
    (triples (centers a q N)).card ≤ 24*N := by
  let S := (range 4 ×ˢ range (6*N)).image (fun u => u.1*a+q*u.2)
  have hc : triples (centers a q N) ⊆ S := by
    intro x hx
    rcases mem_image.mp hx with ⟨⟨u,v,w⟩,h,rfl⟩
    simp only [mem_product] at h
    obtain ⟨b,i,hb,hi,hu⟩ := center_labels h.1
    obtain ⟨c,j,hc,hj,hv⟩ := center_labels h.2.1
    obtain ⟨d,k,hd,hk,hw⟩ := center_labels h.2.2
    refine mem_image.mpr ⟨(b+c+d,i+j+k), ?_, ?_⟩
    · simp only [mem_product,mem_range]
      constructor <;> omega
    · change (b+c+d)*a+q*(i+j+k) = u+v+w
      rw [hu,hv,hw]
      ring
  apply le_trans (card_le_card hc)
  apply le_trans card_image_le
  rw [card_product,card_range,card_range]
  omega

/-- The toric exponents differ by g, while the two additive
coordinates differ by p. The sign covers both kinds of Frobenius. -/
theorem affine_pair (t g h p s : ℤ) (hp : p = h*g+s) :
    h*t - (h*(t-g)-s) = p ∧ t-(t-g) = g := by
  constructor <;> linarith

theorem retained {A μ ν θ i j b c D : ℕ} (h : j+A*ν+i < D-(θ+A*μ+b))
    (hc : c ≤ ν) : θ+j+A*(μ+c)+(b+i) < D := by
  have := Nat.mul_le_mul_left A hc
  rw [Nat.mul_add]
  omega

theorem omitted {R : Type*} [CommRing R] (I : Ideal R)
    {p a b : R} {A j ν r s : ℕ}
    (hp : p ∈ I) (ha : a ∈ I^A) (hb : b ∈ I) (hs : s ≤ j + A*ν + r) :
    p^j * a^ν * b^r ∈ I^s := by
  apply Ideal.pow_le_pow_right hs
  rw [pow_add]
  exact Ideal.mul_mem_mul (omitted_term I hp ha le_rfl) (Ideal.pow_mem_pow hb _)

private theorem power_step {u v : ℝ} (hu : 1 ≤ u) (hv : 0 < v)
    (hc : v^3 = u^3+1) : 1/u^5 ≤ 48*(1/u^2 - 1/v^2) := by
  have h : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hvv : v ≤ 2*u := by
    by_contra! hbad
    have := pow_lt_pow_left₀ hbad (show (0:ℝ) ≤ 2*u by positivity) (show 3 ≠ 0 by decide)
    linarith only [this,hc,one_le_pow₀ (n := 3) hu]
  have hv2 : v^2 ≤ 4*u^2 := by
    linarith only [pow_le_pow_left₀ hv.le hvv 2]
  have hsum : u^2+u*v+v^2 ≤ 7*u^2 := by
    linarith only [hv2,mul_le_mul_of_nonneg_left hvv h.le]
  have hp : v^2*(u^2+u*v+v^2) ≤ 4*u^2*(7*u^2) :=
    mul_le_mul hv2 hsum (by positivity) (by positivity)
  have he : (v^2-u^2)*(u^2+u*v+v^2) = u+v := by
    linear_combination (u+v)*hc
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < u^2+u*v+v^2 by positivity)
  linarith only [hp,congrArg (fun x : ℝ => 48*u^3*x) he,
    show 0 < u^4 by positivity, show 0 < u^3*v by positivity]

private theorem harmonic_step {x : ℝ} (h : 1 ≤ x) :
    1/x ≤ 2*(Real.log (x+1)-Real.log x) := by
  have hx : 0 < x := by linarith
  have hf := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div hx.ne' (by positivity : x+1 ≠ 0)] at hf
  have hm : 1/x ≤ 2*(1 - x/(x+1)) := by
    field_simp
    linarith
  linarith

/-- Summation of the two terms in the estimate for a fixed index.
Here r(h) is the positive cube root of h for h ≥ K. -/
theorem coindex_sum (a r : ℕ → ℝ) (K N : ℕ) {B C : ℝ}
    (hk : 0 < K) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hr : ∀ i ≥ K, 1 ≤ r i ∧ r i^3 = i)
    (ha : ∀ i ≥ K, i < K+N → a i ≤ B * (1/r i^5) + C * (1/(i:ℝ))) :
    (∑ j ∈ range N, a (K+j)) ≤
      48*B*(1/r K^2 - 1/r (K+N)^2) + 2*C*(Real.log (K+N : ℕ)-Real.log K) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h₀ : K ≤ K+N := by omega
    obtain ⟨hu,eu⟩ := hr _ h₀
    obtain ⟨hv,ev⟩ := hr (K+N+1) (by omega)
    have h1 := power_step hu (by linarith : 0 < r (K+N+1)) (by rw [ev,eu]; push_cast; ring)
    have h2 := harmonic_step (x := ((K+N : ℕ) : ℝ)) (by exact_mod_cast show 1 ≤ K+N by omega)
    have hi := ih fun i h y => ha i h (by omega)
    have hj := ha _ h₀ (by omega)
    rw [sum_range_succ,Nat.add_succ, Nat.cast_succ]
    linarith only [hi,hj,mul_le_mul_of_nonneg_left h1 hb,mul_le_mul_of_nonneg_left h2 hc]

theorem progression_saving (η ε : ℝ) :
    (4*(3/5+η)+(3/5-4*η-ε))/3 = 1-ε/3 := by ring

theorem coindex_saving (η ε : ℝ) :
    (5*(3/5+η)-2*(5/2*η+ε))/3 = 1-2*ε/3 := by ring

end PrimeSumset

#print axioms PrimeSumset.triples_card
#print axioms PrimeSumset.affine_pair
#print axioms PrimeSumset.retained
#print axioms PrimeSumset.omitted
#print axioms PrimeSumset.coindex_sum
#print axioms PrimeSumset.progression_saving
#print axioms PrimeSumset.coindex_saving
