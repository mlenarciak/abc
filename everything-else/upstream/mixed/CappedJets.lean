module

/- Adapted from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   The final inflation step is adapted from Decoder.JetDecode.
   The new joint estimate uses the degree of the translated residual
   in each exceptional channel, before multiplication by the test. -/

public import OAI.NumberTheory.ABC.Decoder.JetDecode
import all OAI.NumberTheory.ABC.Decoder.JetDecode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.Capped

open OAI.NumberTheory.ABC.Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {s p q n : ℕ} {a D : ℝ}

/-- Weight of a translated residual in a single channel. -/
def ch (p : ℕ) (i : Fin n) (x : Fin n × Slot s) : ℝ :=
  if x.1 = i then smallWt p x.2 else 0

theorem weight_ch (i : Fin n) (m : (Fin n × Slot s) →₀ ℕ) :
    weight (ch p i) m = weight (smallWt p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [ch]
  · intro j _ hj
    simp [ch,hj,weight_apply]

/-- At each used joint coefficient, the residual part spends at most
the packet aperture in good channels and its own cap in bad channels. -/
private theorem joint_budget (ha : 0 ≤ a) (hD : 0 ≤ D) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p s q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1))
    (u m : (Fin n × Slot s) →₀ ℕ)
    (cut : ∀ j, weight (ch p j) m ≤ D * q * (p : ℝ)^(s-1))
    (eq : u+m = joint Subtype.val v) :
    weight (fun x => smallWt p x.2) m ≤
      (a + β * D) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := D * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [weight_eq_sum_curry]
  calc
    _ ≤ ∑ j : Fin n, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change weight (smallWt p) (m.curry j) ≤ _
      rw [← weight_ch j m]
      split
      · exact (cut j).trans (le_add_of_nonneg_left ha')
      · rw [add_zero]
        refine (le_add_of_nonneg_left (weight_nonneg (w := ch p j) ?_ u)).trans ?_
        · intro x
          unfold ch
          split
          · exact smallWt_nonneg ..
          · exact le_rfl
        rw [← map_add,eq,weight_ch,joint,curry_joinAddEquiv]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring

variable [Fact p.Prime] [NeZero s] {o : Orbit p s}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}

/-- Keep the usable small-weight cap after translating the residual. -/
def Residual (q : ℕ) (D : ℝ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot s) (ZMod p)) : Prop :=
  Decoder.Residual q o g radius f ∧
  ∀ i, Deg (ch p i) (D * q * (p : ℝ)^(s-1))
    (inBlocks (fun j => o.point (g j)) f)

theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hD : 0 ≤ D) (hr : (a + β * D) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → G s ℤ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ d d', Residual q D o g radius
      ((F * S.map (C (σ := Fin n × Slot s))) d d' - C (target d d'))) :
    inflate Subtype.val (Aperture.embed (p := p) (s := s) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p s q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b d d'
  refine ⟨support_tested ha' b (h d d').1.1, ?_⟩
  intro v c nz
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun w hw => ?_
  by_cases hm : w.2 ∈ (inBlocks (fun j => o.point (g j))
      ((F * S.map (C (σ := Fin n × Slot s))) d d' - C (target d d'))).support
  · rw [((h d d').1.2.coeff_eq_zero ((joint_budget ha hD J hJ v ?_ w.1 w.2
      (fun i => (h d d').2 i _ hm) (Finset.mem_antidiagonal.mp hw)).trans hr)), mul_zero]
    intro j hj
    exact le_of_not_gt fun hx =>
      nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]

end OAI.NumberTheory.ABC.Decoder.Capped
