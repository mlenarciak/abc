module

/- Adapted from the Rees and truncation arguments of OpenAI/math, revision
   0a7d702, Apache-2.0. The output cutoff now depends on the power
   and on the two vanishing orders. -/
public import OAI.NumberTheory.ABC.Count.Recipe
public import OAI.NumberTheory.ABC.Count.PullBounds
public import OAI.NumberTheory.ABC.Count.Encoding
import all OAI.NumberTheory.ABC.Count.Recipe
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt Count MvPolynomial
open Finsupp (weight)

variable {s p e : ℕ} {θ A B L : ℝ} {K : Type*} [CommRing K]

/-- The input pays one shift at the first positive slot and two later. -/
def rate (θ : ℝ) (j : ℕ) : ℝ :=
  if j=0 then 0 else max (1-θ) ((j:ℝ)-2*θ)

def energy' (p : ℕ) (θ : ℝ) (i : Slot s) := rate θ i.2.val * wt p i

def after (p : ℕ) (θ : ℝ) (i : Slot s) :=
  energy' p θ i + θ * (if i.1=0 ∧ 2 ≤ i.2.val then wt p i else 0)

def grade (p : ℕ) (θ : ℝ) (n : ℕ) : Slot s → ℝ :=
  if n=0 then energy' p θ else after p θ

lemma rate_pos (hθ : θ < 1) {j : ℕ} (hj : 0 < j) : 0 < rate θ j := by
  rw [rate,ite_eq_right hj.ne']
  exact lt_of_lt_of_le (sub_pos.mpr hθ) (le_max_left ..)

lemma rate_ge (hθ : 0 ≤ θ) (j : ℕ) : (j:ℝ)-2*θ ≤ rate θ j := by
  rw [rate]
  split
  · subst j; simp; linarith
  · exact le_max_right ..

lemma rate_le (hθ : 0 ≤ θ) (j : ℕ) : rate θ j ≤ j := by
  rw [rate]
  split
  · exact Nat.cast_nonneg _
  · rename_i h
    have hu : 1 ≤ (j:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)
    exact max_le (by linarith) (by linarith)

lemma rate_high (hθ : θ ≤ 1) {j : ℕ} (hj : 2 ≤ j) :
    rate θ j = (j:ℝ)-2*θ := by
  have hu : (2:ℝ) ≤ j := by exact_mod_cast hj
  rw [rate,ite_eq_right (by omega),max_eq_right (by linarith)]

lemma rate_mono (hθ : θ ≤ 1) {j l : ℕ} (h : j ≤ l) : rate θ j ≤ rate θ l := by
  by_cases hj : j=0
  · subst j
    rw [rate,ite_eq_left rfl,rate]
    split
    · exact le_rfl
    · exact le_trans (by linarith) (le_max_left ..)
  · rw [rate,ite_eq_right hj,rate,ite_eq_right (by omega)]
    exact max_le_max le_rfl (sub_le_sub (Nat.cast_le.mpr h) le_rfl)

lemma energy'_zero (p : ℕ) [NeZero s] (i : Fin 2) :
    energy' p θ (i,(0:Fin s)) = 0 := by
  simp [energy',rate]

lemma energy'_nonneg (hθ : θ ≤ 1) (p : ℕ) (i : Slot s) : 0 ≤ energy' p θ i := by
  have := rate_mono (j:=0) hθ (Nat.zero_le i.2.val)
  simp [rate] at this
  exact mul_nonneg (by simpa [rate] using this) (Witt.wt_nonneg p i)

lemma grade_ge (hθ : 0 ≤ θ) (p n : ℕ) (i : Slot s) :
    energy' p θ i ≤ grade p θ n i := by
  rw [grade]
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (mul_nonneg hθ (by split; exact Witt.wt_nonneg p i; exact le_rfl))

/-- The shifted filtration survives any Witt-linear change of coordinates. -/
theorem pull_energy [Fact p.Prime] {f : WP (Fin 2) s K}
    (hθ : θ ≤ 1) (c : Matrix (Fin 2) (Fin 2) (W p s K)) (hf : Deg (energy' p θ) L f) :
    Deg (energy' p θ) L (pull c f) := by
  apply hf.waeval
  intro i j
  let r := rate θ j.val
  let tr := W.trunc (t := j.val+1) (p:=p) (R:=WP (Fin 2) s K) j.isLt
  have hw (l : Fin 2) : WDeg (energy' p θ) r (tr (wx l)) := by
    intro k
    unfold tr
    rw [W.slot_trunc,slot_wx]
    apply Deg.X
    unfold energy' wt r
    rw [Fin.val_castLE]
    exact mul_le_mul_of_nonneg_right (rate_mono hθ (Nat.le_of_lt_succ k.isLt)) (by positivity)
  have hc (z : W p s K) : WDeg (energy' p θ) 0 (tr (W.map C z)) := by
    intro k
    unfold tr
    rw [W.slot_trunc]
    exact WDeg.map_C _
  have hx : WDeg (energy' p θ) r
      (tr (((c.map (W.map C)).mulVec wx) i)) := by
    rw [Matrix.mulVec,dotProduct,map_sum]
    apply WDeg.sum
    intro l _
    rw [Matrix.map_apply,map_mul]
    simpa only [zero_add] using (hc (c i l)).mul (hw l)
  exact hx (Fin.last _)

variable [NeZero s]

/-- An output weight may be negative at the X-base slot. -/
def output (p e : ℕ) (θ : ℝ) : Slot s → ℝ :=
  after p θ + θ • ((1-2/(e:ℝ)) • xWt p - xBase)

private lemma output_le (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (i : Slot s) :
    output p e θ i ≤ (energy p - (2*θ/e) • xWt p : Slot s → ℝ) i := by
  rcases i with ⟨i,j⟩
  simp only [output,after,energy',energy,wt,xWt,xBase,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      simp [rate]
      exact le_of_eq (by ring)
    · have hpos : 1 ≤ j.val := Nat.pos_of_ne_zero (by simpa using hj)
      by_cases hj' : 2 ≤ j.val
      · simp [hj,hj',rate_high hθ' hj']
        exact le_of_eq (by ring)
      · have ho : j.val=1 := by omega
        simp [hj,ho,rate,max_eq_left (show 1-2*θ ≤ 1-θ by linarith)]
        exact le_of_eq (by ring)
  · simp [hi]
    exact mul_le_mul_of_nonneg_right (rate_le hθ _) (by positivity)

/-- The pure-power substitution loses one shifted amount on the source
and gains it once for every positive output copy. -/
theorem power_energy_base [Fact p.Prime] [CharP K p] {f : WP (Fin 2) s K}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (he : 0 < e)
    (hf : Deg (energy' p θ - (2*θ) • xBase) L f) : Deg (output p e θ) L (powX p e f) := by
  refine hf.waeval (Fin.forall_fin_two.mpr ⟨?_,?_⟩)
  · intro j
    have hw : WHomog (xWt p) 1 (wx 0 : W p s (WP (Fin 2) s K)) := by
      intro i
      rw [one_mul,slot_wx]
      exact Homog.X (by simp [xWt,wt])
    have hd := (WEnergy.wx (p:=p) (s:=s) (R:=K) (i:=(0:Fin 2))).pow e j
    have hh := hw.pow e j
    refine Deg.mono_weight ?_ (output_le (p:=p) (e:=e) hθ hθ')
    intro a ha
    rw [weight_sub,weight_smul,hh a ha]
    have he' : (e:ℝ) ≠ 0 := by positivity
    rw [show 2*θ / (e:ℝ) * (e * 1 * (p:ℝ)^j.val) = 2*θ*(p:ℝ)^j.val by field_simp]
    have hx := mul_le_mul_of_nonneg_right (rate_ge hθ j.val) (show 0 ≤ (p:ℝ)^j.val by positivity)
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hj : j=0
    · subst j
      simp [energy',wt,xBase,rate]
      simpa using hd a ha
    · simp [xBase,hj,energy',wt]
      linarith only [hd a ha,hx]
  · intro j
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,slot_wx]
    exact Deg.X (by simp [output,after,xWt,xBase])

/-- An actual violation forces a strictly lower input-energy cutoff. -/
theorem violation_source [Fact p.Prime] [CharP K p] {f : WP (Fin 2) s K}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (he : 2 ≤ e)
    (hf : Deg (energy' p θ - (2*θ) • xBase) L f) (hw : Low (xWt p) A f)
    {a : Exps s} (ha : a ∈ (powX p e f).support)
    (hb : (a (0,0):ℝ) ≤ B) :
    weight (after p θ) a + θ*(((e:ℝ)-2)*A-B) ≤ L := by
  have hh := power_energy_base hθ hθ' (by omega) hf a ha
  have hk := low_pow hw e a ha
  rw [output,weight_add,weight_smul,weight_sub,weight_smul,xBase_eq] at hh
  have he' : 0 < (e:ℝ) := by positivity
  have ht : 0 ≤ 1-2/(e:ℝ) :=
    sub_nonneg.mpr (div_le_one he' |>.mpr (by exact_mod_cast he))
  have hz : (1-2/(e:ℝ))*((e:ℝ)*A) = ((e:ℝ)-2)*A := by field_simp
  have hl := mul_le_mul_of_nonneg_left hk ht
  rw [hz] at hl
  linarith only [hh,mul_le_mul_of_nonneg_left hl hθ,mul_le_mul_of_nonneg_left hb hθ]


/-- Separate caps on the two tails force base mass in the aligned coordinate.
It saves twice that mass in the energy of the output. -/
theorem violation_shift [Fact p.Prime] [CharP K p] {f : WP (Fin 2) s K}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (he : 2 ≤ e)
    (hf : Deg (energy' p θ) L f) (hw : Low (xWt p) A f)
    {a : Exps s} (ha : a ∈ (powX p e f).support)
    (hb : (a (0,0):ℝ) ≤ B) {J : ℝ} (hj : Low xBase J f) :
    weight (after p θ) a + θ*(((e:ℝ)-2)*A-B+2*J) ≤ L := by
  have hh : Deg (energy' p θ - (2*θ) • xBase) (L-(2*θ)*J) f := by
    intro b hb'
    rw [weight_sub,weight_smul]
    exact sub_le_sub (hf b hb') (mul_le_mul_of_nonneg_left (hj b hb') (by positivity))
  linarith only [violation_source hθ hθ' he hh hw ha hb]

#print axioms violation_shift
end ABCHeight.Separate
