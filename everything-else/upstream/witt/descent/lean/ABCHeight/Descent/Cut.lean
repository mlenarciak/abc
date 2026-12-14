import ABCHeight.Descent.Reindex
import ABCHeight.Descent.HasseExact

/-!
# Hasse extraction with all low-degree and translated costs retained
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [Field F]

def cut (β : σ →₀ ℕ) (P : ZP σ F) : ZP σ F := unpack (hasse β (pack P))

lemma pack_cut (β : σ →₀ ℕ) (P : ZP σ F) : pack (cut β P) = hasse β (pack P) :=
  pack_unpack _

lemma cut_shift (w : σ → ℕ) (c : F) (β : σ →₀ ℕ) (P : ZP σ F) :
    cut β (translate w c P) = translate w c (cut β P) := by
  rw [cut,pack_translate,hasse_shift,cut,shift_unpacked]

lemma cut_origin {P : ZP σ F} {β d : σ →₀ ℕ} {l : ℕ}
    (h : ((pack (cut β P)).coeff d).coeff l ≠ 0) :
    ((pack P).coeff (d+β)).coeff l ≠ 0 := by
  obtain ⟨t,ht⟩ := hasse_multiple (pack P) d β
  intro he
  rw [pack_cut,ht,nsmul_eq_mul,← map_natCast C,coeff_C_mul,he,mul_zero] at h
  contradiction

lemma cut_nonzero {P : ZP σ F} {β d : σ →₀ ℕ} (hs : Separate d β)
    (h : d+β ∈ (pack P).support) : cut β P ≠ 0 := by
  have he : d ∈ (pack (cut β P)).support := by
    rwa [MvPolynomial.mem_support_iff,pack_cut,hasse_disjoint _ _ _ hs,
      ← MvPolynomial.mem_support_iff]
  exact fun hz => MvPolynomial.support_nonempty.mp ⟨d,he⟩ (by rw [hz,map_zero])

lemma cut_mass {P : ZP σ F} {β : σ →₀ ℕ} (hn : cut β P ≠ 0) :
    mass (cut β P)+β.degree ≤ mass P := by
  obtain ⟨d,hd,hq⟩ := mass_witness (pack_ne hn)
  rw [mass,← hq,← map_add]
  rw [pack_cut] at hd
  exact MvPolynomial.le_totalDegree (hasse_origin hd)

lemma Strong.cut' {P : ZP σ F} {β : σ →₀ ℕ} (h : Strong (mass P) P) (hn : cut β P ≠ 0) :
    Strong (mass (cut β P)) (cut β P) := by
  have hm := cut_mass hn
  intro d
  rw [X_pow_dvd_iff]
  intro l hl
  have he := h (d+β)
  rw [map_add,X_pow_dvd_iff] at he
  exact not_ne_iff.mp (fun hh => cut_origin hh (he l (by omega)))

lemma Cap.cut' {P : ZP σ F} {B D : ℝ} {W : σ → ℝ}
    (h : Cap (charge B W) D P) (β : σ →₀ ℕ) :
    Cap (charge B W) (D - Finsupp.weight W β) (cut β P) := by
  rw [cap_iff_coeff] at h ⊢
  intro d l hd
  have he := h _ _ (cut_origin hd)
  rw [map_add] at he
  linarith

lemma Tag.cut' {P : ZP σ F} {β : σ →₀ ℕ} {w : σ → ℕ} {c : F} {D : ℝ}
    (h : Tag (mass P) D (translate w c P)) (hn : cut β P ≠ 0) :
    Tag (mass (cut β P)) D (translate w c (cut β P)) := by
  have hm : (mass (cut β P):ℝ)+β.degree ≤ mass P := by exact_mod_cast cut_mass hn
  rw [tag_iff,source] at h ⊢
  rw [← cut_shift]
  exact (h.cut' β).mono (by rw [weight_uniform]; linarith)

lemma range_packed {w : σ → ℕ} {r : ℕ} {P : ZP σ F} :
    InRange w ((r:ℝ)+2) P ↔
      ∀ d ∈ (pack P).support, ∀ i ∈ d.support, w i ≤ r := by
  constructor
  · intro h d hd i hi
    have hc := leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
    rw [← coeff_natDegree,pack_coeff,← MvPolynomial.mem_support_iff] at hc
    have hh : (w i:ℝ)+2 ≤ (r:ℝ)+2 := h _ hc (some i) (by simpa using hi)
    exact_mod_cast (le_of_add_le_add_right hh)
  intro h e he i hi
  cases i with
  | none => exact True.intro
  | some i =>
    have hn : e.some ∈ (pack P).support := by
      rw [MvPolynomial.mem_support_iff]
      intro hz
      have hh := MvPolynomial.mem_support_iff.mp he
      rw [← Finsupp.optionElim_some e,← pack_coeff,hz,coeff_zero] at hh
      contradiction
    have hh := h e.some hn i (by simpa using hi)
    exact add_le_add_left (Nat.cast_le.mpr hh) _

lemma InRange.cut' {w : σ → ℕ} {r : ℕ} {P : ZP σ F}
    (h : InRange w ((r:ℝ)+2) P) (β : σ →₀ ℕ) :
    InRange w ((r:ℝ)+2) (cut β P) := by
  rw [range_packed] at h ⊢
  intro d hd i hi
  rw [pack_cut] at hd
  apply h _ (hasse_origin hd) i
  rw [Finsupp.mem_support_iff,Finsupp.add_apply]
  rw [Finsupp.mem_support_iff] at hi
  omega

end ABCHeight.Descent.Tangent
