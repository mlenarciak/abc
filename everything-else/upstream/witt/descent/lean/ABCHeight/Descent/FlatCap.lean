import ABCHeight.Descent.Packing

/-!
# Simultaneous support transfer for the ordinary amplitude

The weights of the variables λ, z, B and X are a, v, b and W_i.
The criterion a+w_i v ≤ W_i is imposed only on slots used by P.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {F σ : Type*} [CommRing F]

def lifted (w : σ → ℕ) : ZP σ F →+* MP (Full σ) F :=
  specialize C base fun i => slot i + amp * delta ^ w i

def layer (w : σ → ℕ) (μ : ℕ) (P : ZP σ F) : ZP σ (Polynomial F) :=
  (amplitude w (pack P)).coeff μ

lemma layer_peak (w : σ → ℕ) (P : ZP σ F) :
    layer w (width w P) P = peak w (pack P) := rfl

lemma lifted_family (w : σ → ℕ) (P : ZP σ F) :
    family (lifted w P) = (amplitude w (pack P)).map flat := by
  suffices (family.comp (lifted w) : ZP σ F →+* Polynomial (MP (Slice σ) F)) =
      (Polynomial.mapRingHom flat).comp ((amplitude w).comp pack) by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [lifted,family,flat,amplitude,pack,specialize]
  cases i <;> simp [lifted,family,flat,amplitude,pack,specialize,point,slot,amp,base,delta]

variable [Nontrivial F]

lemma flat_cap (w : σ → ℕ) (μ : ℕ) {P : ZP σ F} {a v b D : ℝ} {W : σ → ℝ}
    (h : Cap (charge b W) D P)
    (hw : ∀ d ∈ P.support, ∀ i, some i ∈ d.support → a + w i * v ≤ W i) :
    Cap (charge v (charge b W)) (D-μ*a) (flat (layer w μ P)) := by
  let V := charge a (charge v (charge b W))
  have hl : Cap V D (lifted w P) := by
    refine h.subst_on _ ?_
    intro d hd i hi
    cases i with
    | none => exact Cap.var V (some (some none))
    | some i =>
      have hx : Cap V (W i) (slot i : MP (Full σ) F) := Cap.var V (some (some (some i)))
      have ht : Cap V v (delta : MP (Full σ) F) := Cap.var V (some none)
      have hu : Cap V a (amp : MP (Full σ) F) := Cap.var V none
      exact hx.add ((hu.mul (ht.pow (w i))).mono (by rw [nsmul_eq_mul]; exact hw d hd i hi))
  have he : flat (layer w μ P) = (family (lifted w P)).coeff μ := by
    rw [lifted_family,Polynomial.coeff_map,layer]
  rw [he,family_eq]
  exact hl.slice μ

lemma layer_cost (w : σ → ℕ) (μ : ℕ) {P : ZP σ F} {a v b D : ℝ} {W : σ → ℝ}
    (h : Cap (charge b W) D P)
    (hw : ∀ d ∈ P.support, ∀ i, some i ∈ d.support → a + w i * v ≤ W i)
    {d : σ →₀ ℕ} {l j : ℕ}
    (hn : (((family (layer w μ P)).coeff j).coeff d).coeff l ≠ 0) :
    j * v + (l * b + Finsupp.weight W d) ≤ D-μ*a := by
  rw [← flat_coeff,← mem_support_iff] at hn
  have ht := flat_cap w μ h hw _ hn
  rw [weight_option,weight_option] at ht
  exact ht

end ABCHeight.Descent.Tangent
