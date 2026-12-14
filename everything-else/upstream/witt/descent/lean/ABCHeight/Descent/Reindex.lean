import ABCHeight.Descent.Admissible

/-!
# Changing the consecutive slot origin
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ τ : Type*} [CommRing F]

lemma cap_iff_coeff {B D : ℝ} {W : σ → ℝ} {P : ZP σ F} :
    Cap (charge B W) D P ↔ ∀ (d : σ →₀ ℕ) (l : ℕ),
      ((pack P).coeff d).coeff l ≠ 0 → l*B + Finsupp.weight W d ≤ D := by
  constructor
  · intro h d l hd
    rw [pack_coeff,← MvPolynomial.mem_support_iff] at hd
    rw [← weight_option]
    exact h _ hd
  intro h e he
  rw [← Finsupp.optionElim_some e] at he ⊢
  rw [weight_option]
  exact h _ _ (by rw [pack_coeff]; exact MvPolynomial.mem_support_iff.mp he)

lemma Cap.reindex {A : MP σ F[X]} {T : MP τ F[X]}
    {f : σ → τ} (hf : Function.Injective f) (hr : MvPolynomial.rename f A = T)
    {B D : ℝ} {W : τ → ℝ} (h : Cap (charge B W) D (unpack T)) :
    Cap (charge B (W ∘ f)) D (unpack A) := by
  rw [cap_iff_coeff,pack_unpack] at h ⊢
  intro d l hd
  have he := h (Finsupp.mapDomain f d) l
    (by rw [← hr,MvPolynomial.coeff_rename_mapDomain f hf]; exact hd)
  rw [Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj hf] at he
  exact he

lemma Strong.reindex {A : MP σ F[X]} {T : MP τ F[X]}
    {f : σ → τ} (hf : Function.Injective f) (hr : MvPolynomial.rename f A = T)
    {M : ℕ} (h : Strong M (unpack T)) :
    Strong M (unpack A) := by
  intro d
  have he := h (Finsupp.mapDomain f d)
  rw [Finsupp.degree_mapDomain,pack_unpack,← hr,MvPolynomial.coeff_rename_mapDomain f hf] at he
  rw [pack_unpack]
  exact he

lemma reindex_mass {A : MP σ F[X]} {T : MP τ F[X]}
    {f : σ → τ} (hf : Function.Injective f) (hr : MvPolynomial.rename f A = T) :
    mass (unpack A) = T.totalDegree := by
  rw [mass,pack_unpack,← hr]
  refine le_antisymm ?_ (MvPolynomial.totalDegree_rename_le _ _)
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le ?_
  intro d hd
  have he : Finsupp.mapDomain f d ∈ (MvPolynomial.rename f A).support := by
    rwa [MvPolynomial.mem_support_iff,MvPolynomial.coeff_rename_mapDomain f hf,
      ← MvPolynomial.mem_support_iff]
  have hs : (Finsupp.mapDomain f d).degree ≤ (MvPolynomial.rename f A).totalDegree :=
    MvPolynomial.le_totalDegree he
  rwa [Finsupp.degree_mapDomain] at hs

lemma shift_reindex (w : τ → ℕ) (f : σ → τ) (c : F) (A : MP σ F[X]) :
    MvPolynomial.rename f (shift (w ∘ f) c A) = shift w c (MvPolynomial.rename f A) := by
  suffices (MvPolynomial.rename f).toRingHom.comp (shift (w ∘ f) c) =
      (shift w c).comp (MvPolynomial.rename f).toRingHom by
    exact DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext <;> simp [shift]

lemma shift_unpacked (w : σ → ℕ) (c : F) (A : MP σ F[X]) :
    translate w c (unpack A) = unpack (shift w c A) := by
  rw [← unpack_pack (translate w c (unpack A)),pack_translate,pack_unpack]

lemma Tag.reindex {A : MP σ F[X]} {T : MP τ F[X]}
    {f : σ → τ} (hf : Function.Injective f) (hr : MvPolynomial.rename f A = T)
    {M D : ℝ} {w : τ → ℕ} {c : F} (h : Tag M D (translate w c (unpack T))) :
    Tag M D (translate (w ∘ f) c (unpack A)) := by
  rw [tag_iff,shift_unpacked] at h ⊢
  have hs : MvPolynomial.rename f (shift (w ∘ f) c A) = shift w c T := by
    rw [shift_reindex,hr]
  have he := Cap.reindex (W:=fun _ => -2) (B:=1) (D:=D-2*M) hf hs h
  simpa only [source,Function.comp_def] using he

end ABCHeight.Descent.Tangent
