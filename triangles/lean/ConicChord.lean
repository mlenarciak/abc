import ConicGap

/-!
# Counting by chords on the quarter circle

For coprime sums a + b = c, a ≤ b and c ≤ H, set
x = √(a/c), y = √(b/c). In one sign class with fixed squarefree
parts of product D, distinct points have squared distance ≥ 2D/H.
The function x - y takes values in [-1,0] and stretches every chord.
We retain the factor two in the bound, including the case D > H/2.
-/

namespace TriangleCount

open FreshFactor (sf)
open Real (sqrt)
open Finset

noncomputable section

variable {u v w : Pair} {a b c d X Z D H : ℕ}

def chordX (u : Pair) : ℝ := sqrt (A u / (C u : ℝ))
def chordY (u : Pair) : ℝ := sqrt (B u / (C u : ℝ))

def chord (u : Pair) : ℝ := 1 + chordX u - chordY u

private theorem unit (hu : Valid H u) : chordX u ^ 2 + chordY u ^ 2 = 1 := by
  have hc : 0 < (C u : ℝ) := by exact_mod_cast hu.cpos
  unfold chordX chordY
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div]
  simpa [C] using div_self hc.ne'

theorem chord_bounds (hu : Valid H u) : chord u ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : 0 ≤ chordX u := Real.sqrt_nonneg _
  have hxy : chordX u ≤ chordY u := Real.sqrt_le_sqrt <|
    div_le_div_of_nonneg_right (by exact_mod_cast hu.le) (by positivity)
  have hy : chordY u ≤ 1 := by nlinarith [unit hu, sq_nonneg (chordX u)]
  unfold chord
  constructor <;> linarith

private theorem dot_term (hc : 0 < c) (hd : 0 < d)
    (hz : Z^2 = c*d) (hx : X^2 = a*b) :
    sqrt (a / (c : ℝ)) * sqrt (b / (d : ℝ)) * Z = X := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hz' : (Z : ℝ)^2 = c*(d : ℝ) := by exact_mod_cast hz
  have hx' : (X : ℝ)^2 = a*(b : ℝ) := by exact_mod_cast hx
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hz', hx']
  field_simp

private theorem chord_sq (hu : Valid H u) (hv : Valid H v) (hs : key sf u = key sf v)
    (hlt : A u * C v < A v * C u) :
    2 * (defect u v : ℝ) ≤ (chord v - chord u)^2 * H := by
  obtain ⟨h₁,h₂,h₃⟩ := mixed_products hs
  have hx : chordX u ≤ chordX v := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by exact_mod_cast hu.cpos) (by exact_mod_cast hv.cpos)).mpr
    exact_mod_cast hlt.le
  have hy : chordY v ≤ chordY u := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by exact_mod_cast hv.cpos) (by exact_mod_cast hu.cpos)).mpr
    have le : B v * C u ≤ B u * C v := by unfold C at *; nlinarith
    exact_mod_cast le
  let Z := mixed (C u) (C v)
  have hZ : (Z : ℝ) ≤ H := by
    have hs' : Z^2 ≤ H^2 := h₃.trans_le (by rw [sq]; exact Nat.mul_le_mul hu.bound hv.bound)
    exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hs'
  have hp : chordX u * chordX v * Z = mixed (A u) (A v) := dot_term hu.cpos hv.cpos h₃ h₁
  have hq : chordY u * chordY v * Z = mixed (B u) (B v) := dot_term hu.cpos hv.cpos h₃ h₂
  calc
    _ = ((chordX v - chordX u)^2 + (chordY u - chordY v)^2) * (Z : ℝ) := by
      rw [defect, Nat.cast_sub (mixed_le hu hv hs), Nat.cast_add, ← hp, ← hq]
      change 2 * ((Z : ℝ) - _) = _
      linear_combination -(Z : ℝ) * (unit hu) - (Z : ℝ) * (unit hv)
    _ ≤ (chord v - chord u)^2 * (Z : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold chord
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (sq_nonneg _)

/-- In a sign class the stretched chord coordinate gives unit gaps at this scale. -/
theorem chord_spacing (hu : Valid H u) (hv : Valid H v) (hw : Valid H w)
    (huw : key sf u = key sf w) (hvw : key sf v = key sf w)
    (hl : label u w = label v w) (hD : 0 < D) (he : triple sf u = D)
    (hlt : A u * C v < A v * C u) :
    let q := sqrt ((H : ℝ) / (2 * D))
    1 ≤ (q * chord v - q * chord u)^2 := by
  let q := sqrt ((H : ℝ) / (2 * D))
  have hs := huw.trans hvw.symm
  have hp := delta_pos hs hlt
  have hd : D ∣ defect u v := by
    rw [← he]
    exact support_bound hu.sf_squarefree hp
      (fun p hpr hdiv => local_defect hu hv hw huw hvw hl hpr hdiv)
  have he' : (D : ℝ) ≤ defect u v := by exact_mod_cast Nat.le_of_dvd hp hd
  calc
    _ ≤ (H : ℝ) * (chord v - chord u)^2 / (2 * D) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith [chord_sq hu hv hs hlt]
    _ = (q * chord v - q * chord u)^2 := by
      rw [← mul_sub, mul_pow, show q^2 = (H : ℝ) / (2 * D) from Real.sq_sqrt (by positivity)]
      ring

/-- Count a single class by taking floors of the scaled coordinate. -/
theorem chord_class {s : Finset Pair} (hD : 0 < D) (hw : Valid H w)
    (hs : ∀ u ∈ s, Valid H u ∧ triple sf u = D ∧ key sf u = key sf w)
    {j : ℕ} (hj : ∀ u ∈ s, label u w = j) :
    s.card ≤ ⌊sqrt ((H : ℝ) / (2 * D))⌋₊ + 1 := by
  let q := sqrt ((H : ℝ) / (2 * D))
  let f (z : Pair) : ℕ := ⌊q * chord z⌋₊
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have gap (u) (hu : u ∈ s) (v) (hv : v ∈ s) (hlt : A u * C v < A v * C u) :
      f u ≠ f v := by
    obtain ⟨hu₁,hu₂,hu₃⟩ := hs u hu
    obtain ⟨hv₁,_,hv₃⟩ := hs v hv
    have hg : 1 ≤ (q * chord v - q * chord u)^2 :=
      chord_spacing hu₁ hv₁ hw hu₃ hv₃ ((hj u hu).trans (hj v hv).symm) hD hu₂ hlt
    intro he
    have hh (t) (ht : Valid H t) :
        (f t : ℝ) ≤ q * chord t ∧ q * chord t < f t + (1 : ℝ) :=
      ⟨Nat.floor_le (mul_nonneg hq (chord_bounds ht).1), Nat.lt_floor_add_one _⟩
    obtain ⟨hl,hr⟩ := hh u hu₁
    obtain ⟨hl',hr'⟩ := hh v hv₁
    rw [he] at hl hr
    have hl₁ : 0 < 1 + (q * chord v - q * chord u) := by linarith
    have hr₁ : 0 < 1 - (q * chord v - q * chord u) := by linarith
    nlinarith [mul_pos hl₁ hr₁]
  calc
    s.card ≤ (range (⌊q⌋₊ + 1)).card := by
      apply card_le_card_of_injOn f
      · intro u hu
        apply mem_range.mpr
        exact Nat.lt_succ_iff.mpr (Nat.floor_mono
          (mul_le_of_le_one_right hq (chord_bounds (hs u hu).1).2))
      · intro u hu v hv he
        by_contra hne
        rcases lt_or_gt_of_ne ((hs u hu).1.distinct (hs v hv).1 hne) with h|h
        · exact gap u hu v hv h he
        · exact gap v hv u hu h he.symm
    _ = _ := card_range _

/-- The sharper version of the conic fibre bound, with no restriction D ≤ H. -/
theorem conic_chord {s : Finset Pair} (hD : 0 < D)
    (hs : ∀ u ∈ s, Valid H u ∧ triple sf u = D)
    {t : ℕ × ℕ × ℕ} (ht : ∀ u ∈ s, key sf u = t) :
    s.card ≤ D.divisors.card * (⌊sqrt ((H : ℝ) / (2 * D))⌋₊ + 1) := by
  rcases s.eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  apply uniform_key (fun u => label u w)
  · intro u hu
    apply Nat.mem_divisors.mpr
    exact ⟨(hs u hu).2 ▸ Nat.gcd_dvd_left _ _, hD.ne'⟩
  intro j _ S hS he
  exact chord_class hD (hs w hw).1 (fun u hu =>
    ⟨(hs u (hS hu)).1, (hs u (hS hu)).2, (ht u (hS hu)).trans (ht w hw).symm⟩) he

end

end TriangleCount
