import ABCHeight.Descent.Difference

/-!
# A single signed weight accounts for all translated diagonal costs

On the source ring B has weight 1 and every ordinary slot has weight -2.
Two new variables t and u record the shifts z = B+t and λ = c+u.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {F σ : Type*} [CommRing F]

abbrev Slice (σ : Type*) := Option (Option σ)
abbrev Full (σ : Type*) := Option (Slice σ)

def source : Option σ → ℝ := charge 1 (fun _ => -2)
def target [DecidableEq F] (a : ℝ) (c : F) : Full σ → ℝ :=
  charge (-a) (charge (1 - levy a c) source)

def base : MP (Full σ) F := X (some (some none))
def delta : MP (Full σ) F := X (some none)
def amp : MP (Full σ) F := X none
def slot (i : σ) : MP (Full σ) F := X (some (some (some i)))

def translate (w : σ → ℕ) (c : F) : ZP σ F →+* ZP σ F :=
  specialize C (X none) (fun i => X (some i) + C c * X none ^ w i)

def adjust (w : σ → ℕ) (c : F) : ZP σ F →+* MP (Full σ) F :=
  specialize C base fun i => slot i +
    (C c*((base+delta)^w i-base^w i)+amp*(base+delta)^w i)

def diagonal (w : σ → ℕ) (c : F) : ZP σ F →+* MP (Full σ) F :=
  specialize C base fun i => slot i + (amp + C c) * (base+delta)^w i

lemma adjust_translate (w : σ → ℕ) (c : F) (P : ZP σ F) :
    adjust w c (translate w c P) = diagonal w c P := by
  suffices (adjust w c).comp (translate w c) = diagonal w c by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [adjust,translate,diagonal,specialize]
  cases i with
  | none => simp [adjust,translate,diagonal,specialize,point]
  | some i =>
    simp [adjust,translate,diagonal,specialize,point]
    ring

def slotCost (w : σ → ℕ) (a : ℝ) : Option σ → Prop
  | none => True
  | some i => (w i : ℝ) + 2 ≤ a

def InRange (w : σ → ℕ) (a : ℝ) (P : ZP σ F) : Prop :=
  ∀ d ∈ P.support, ∀ i ∈ d.support, slotCost w a i

variable [Nontrivial F] [DecidableEq F]

lemma cap_adjust (w : σ → ℕ) (c : F) {a : ℝ} (ha : 0 ≤ a)
    (i : Option σ) (hw : slotCost w a i) :
    Cap (target a c) (source i)
      (point base (fun j => slot j + (C c*((base+delta)^w j-base^w j)+amp*(base+delta)^w j)) i) := by
  have hb : Cap (target a c) 1 (base : MP (Full σ) F) := Cap.var _ (some (some none))
  cases i with
  | none => exact hb
  | some i =>
    have ht : Cap (target a c) (1-levy a c) (delta : MP (Full σ) F) :=
      Cap.var _ (some none)
    have hu : Cap (target a c) (-a) (amp : MP (Full σ) F) := Cap.var _ none
    have hx : Cap (target a c) (-2) (slot i : MP (Full σ) F) :=
      Cap.var _ (some (some (some i)))
    exact hx.add (Cap.correct c hb ht hu ha hw)

theorem diagonal_cap (w : σ → ℕ) (c : F) {a D : ℝ} (ha : 0 ≤ a)
    {P : ZP σ F} (hw : InRange w a (translate w c P)) (h : Cap source D (translate w c P)) :
    Cap (target a c) D (diagonal w c P) := by
  rw [← adjust_translate]
  exact h.subst_on _ (fun d hd i hi => cap_adjust w c ha i (hw d hd i hi))

end ABCHeight.Descent.Tangent
