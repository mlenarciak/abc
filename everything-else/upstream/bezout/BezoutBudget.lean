module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0. -/
public import BezoutFormal
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.Energy

@[expose] public section
noncomputable section
namespace ABCHeight.Units
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Count OAI.NumberTheory.ABC.Vanishing

variable {p s : ℕ} [Fact p.Prime] {ι R : Type} [Fintype ι] [CommRing R]
variable {e : ι → ℕ} {f : WP (Fin 2) s R} {D : ℝ}

theorem deg_formal {g : ι → ℝ} {x y : ℝ}
    (hf : Deg (scaledWt p ![x+1, y+1]) D f)
    (hg : ∑ i, e i * g i ≤ x) :
    Deg (scaledWt p (Var.assign g y 1 (fun _ => 1))) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · refine WDeg.mul (WDeg.mono ?_ hg) (WDeg.add WDeg.wx_scaled WDeg.wx_scaled)
    exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _
  · exact WDeg.mul WDeg.wx_scaled (WDeg.add WDeg.wx_scaled WDeg.wx_scaled)

theorem deg_formal_energy [CharP R p]
    (hf : Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · refine WEnergy.mul ?_ (WEnergy.add WEnergy.wx WEnergy.wx)
    exact WEnergy.prod fun i _ => WEnergy.wx.pow _
  · exact WEnergy.mul WEnergy.wx (WEnergy.add WEnergy.wx WEnergy.wx)

variable [NeZero s]

theorem deg_residual_cheaper {g : ι → ℝ} {x y d c : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y) (hc : 0 ≤ c)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f)
    (hg : ∑ i, e i * g i ≤ x) (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g y 1 (fun _ => c+1)))
      ((y+1) * D - (y-x) * d + c*r - ∑ i, b i * g i)
      (residual p r e b f) := by
  have ha := deg_formal (OAI.NumberTheory.ABC.Residual.deg_cheaper
    (add_nonneg hy zero_le_one) (add_le_add_left hx (1:ℝ)) hf hf') hg
  rw [add_sub_add_right_eq_sub] at ha
  have hd : Deg (errWt p) r (kept p r e f) := onSupp_keep _ _
  have h : Deg (scaledWt p (Var.assign g y 1 (fun _ => c+1)))
      ((y+1)*D - (y-x)*d + c*r) (kept p r e f) := by
    rw [show scaledWt p (s:=s) (Var.assign g y 1 (fun _ => c+1)) =
      scaledWt p (Var.assign g y 1 (fun _ => 1)) + c • errWt p by
        funext ⟨v,j⟩
        cases v <;> simp [errWt, scaledWt, Var.assign]
        ring]
    exact (ha.keep _).add_weight (hd.scaled hc)
  simpa [residual, scaledWt, Var.base, Var.assign, wt] using h.divAxes Var.base b

theorem deg_residual_energy [CharP R p]
    (hf : Deg (energy p) D f) (r : ℝ) (b : ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  have ha := deg_formal_energy (e:=e) hf
  simpa [residual, kept, Var.base, energy] using
    (ha.keep (fun m => Finsupp.weight (errWt p) m ≤ r)).divAxes Var.base b

#print axioms extract
#print axioms jet_substitute
#print axioms deg_residual_cheaper
end ABCHeight.Units
