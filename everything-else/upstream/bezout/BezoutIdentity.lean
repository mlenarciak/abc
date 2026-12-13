module

/- Polynomial lifts preserving all three multiplicative factors. -/
public import BezoutFormal
import OAI.NumberTheory.ABC.Witt.Expand
public import OAI.NumberTheory.ABC.Rational.Representatives
import all OAI.NumberTheory.ABC.Rational.Agreement
import OAI.NumberTheory.ABC.Rational.Residual
import OAI.NumberTheory.ABC.Count.Pull

@[expose] public section
noncomputable section

namespace ABCHeight.Units
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Count OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Representatives (digitW powers)

section identities

variable {R : Type} [CommRing R]

def err (a : Fin 3 → R) (u v l : R) (i : Fin 3) : R :=
  u*a 0 + v*a 1 - l - ![u,v,0] i * (a 0 + a 1 - a 2)

def balanced (a : Fin 3 → R) (u v l : R) (i : Fin 3) : R :=
  a i * (l + err a u v l i)

theorem identity (a : Fin 3 → R) (u v l : R) :
    balanced a u v l 0 + balanced a u v l 1 = balanced a u v l 2 := by
  simp [balanced,err]
  ring

end identities

variable {s p E : ℕ} {σ : Type} (F : Form σ E) (u v l : MvPolynomial σ ℤ)
variable (z : σ → ℤ)

theorem err_zero (hz : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2))
    (hl : eval z l = eval z (u*F.a 0 + v*F.a 1)) (i : Fin 3) :
    eval z (err F.a u v l i) = 0 := by
  simp [err,hz,hl]

theorem balanced_eval (hz : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2))
    (hl : eval z l = eval z (u*F.a 0 + v*F.a 1)) (i : Fin 3) :
    eval z (balanced F.a u v l i) = eval z (F.a i) * eval z l := by
  rw [balanced,map_mul,map_add,err_zero F u v l z hz hl,add_zero]

variable (p s : ℕ) [Fact p.Prime]

def corrections (ℓ : Fin 3) (i : Fin 2) : W p s (WP σ s (ZMod p)) :=
  digitW p s (err F.a u v l (![ℓ,complementCoord ℓ] i))

def entries (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (F.a (complementCoord ℓ))) (digitW p s l) (corrections F u v l p s ℓ)

variable {p s}

def common (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (balanced F.a u v l 0), digitW p s (balanced F.a u v l 1)] f

theorem common_eval (f : WP (Fin 2) s (ZMod p)) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F u v l f) =
      waeval (p := p) ![eval z (balanced F.a u v l 0),eval z (balanced F.a u v l 1)] f := by
  have hd (g : MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW, RingHom.comp_apply, map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common, algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _, hd _⟩) _

theorem correction_low (hz : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2))
    (hl : eval z l = eval z (u*F.a 0 + v*F.a 1)) (ℓ : Fin 3) (i : Fin 2) :
    WLow (wt p) 1 (W.map (shift (fun a => (z a : W p s (ZMod p)))) (corrections F u v l p s ℓ i)) := by
  let g := err F.a u v l (![ℓ,complementCoord ℓ] i)
  have he : eval z g = 0 := err_zero F u v l z hz hl _
  rw [corrections,digitW,RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [he, Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm

theorem adapted (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    waeval ![
        (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) *
          (digitW p s l + corrections F u v l p s ℓ 0),
        digitW p s (F.a (complementCoord ℓ)) *
          (digitW p s l + corrections F u v l p s ℓ 1)]
        (pull (p := p) (fromDir ℓ) f) = common F u v l f := by
  have he : (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  have hi := fromDir_corrected ℓ (W.map (algebraMap (ZMod p) (WP σ s (ZMod p)))) (digitW p s) (balanced F.a u v l)
  have hz : discrepancy (balanced F.a u v l) ℓ = 0 := by
    unfold discrepancy
    split
    · rw [identity,sub_self]
    · rfl
  rw [hz,map_zero,add_zero] at hi
  rw [waeval_pull,he]
  rw [common, ← hi]
  apply waeval_congr
  simp [balanced, corrections]

end ABCHeight.Units
