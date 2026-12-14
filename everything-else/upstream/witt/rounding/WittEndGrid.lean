import WittEndMain
import Mathlib.Data.Finset.Max

/-!
# Integral refinement of the two endpoint bounds

The opposite degree is bounded from below using the actual last face
term. Thus the two degree allowances can be rounded down separately.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial Filter

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {I : Finset ℕ}
    {f : ℕ → MP k} {n m N i : ℕ} {d : Exp}

theorem endFactor_degree (k : Type*) [Field k] (i b : ℕ) :
    (X^i * (1+X^p)^b : Polynomial k).natDegree = i + p*b := by
  have hp := (Fact.out : p.Prime).pos
  have hc : (1 + X^p : Polynomial k).natDegree = p := by
    simpa only [C_1,add_comm] using
      (natDegree_X_pow_add_C (r := (1 : k)) (n := p))
  have hz : (1 + X^p : Polynomial k) ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hc
    omega
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hz),
    natDegree_X_pow,natDegree_pow,hc,mul_comm b p]

omit [Fact p.Prime] in
theorem Leading.endFactor_dvd (hl : Leading p N I f i d) {b : ℕ}
    (hb : ∀ u ∈ endFace p N I f i d, b ≤ u.2 0) :
    X^i * (1+X^p)^b ∣ endPoly p N I f i d := by
  apply Finset.dvd_sum
  intro u hu
  exact mul_dvd_mul (pow_dvd_pow _ (hl.endFace_data hu).1)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (hb u hu)) _)

variable [Infinite k] [CharP k p]

theorem endpoint_split_at (hn : ∀ i ∈ I, i ≤ n) (hm : Opposite p I f m)
    (hN : endSize p I f N) (hl : Leading p N I f i d) :
    ∃ a b, d 0 = a+b ∧ i+p*a ∈ I ∧ i+p*a ≤ n ∧ i+p*b ≤ m ∧
      (X^i * (1+X^p)^b ∣ endPoly p N I f i d) := by
  have hi : (⟨i,d⟩ : EndTerm) ∈ endFace p N I f i d :=
    endFace_mem.mpr ⟨⟨hl.1,rfl⟩,rfl⟩
  obtain ⟨u,hu,hmin⟩ := (endFace p N I f i d).exists_min_image
    (fun u => u.2 0) ⟨_,hi⟩
  have hdiv := hl.endFactor_dvd hmin
  have hlow := (natDegree_le_of_dvd hdiv hl.endPoly_ne).trans (hl.endPoly_upper hm hN)
  rw [endFactor_degree] at hlow
  have hmem := (endFace_mem.mp hu).1.1.1
  have hidx := (hl.endFace_data hu).2.2
  rw [Index,end_wt_split,mul_add,← add_assoc] at hidx
  have hbound : u.2 0 ≤ d 0 := hmin _ hi
  have he : i+p*(d 0-u.2 0) = u.1 := by
    apply Nat.add_right_cancel (m := p*(u.2 0))
    rw [add_assoc, ← mul_add, Nat.sub_add_cancel hbound]
    exact Nat.add_right_cancel hidx
  refine ⟨d 0-u.2 0,u.2 0,(Nat.sub_add_cancel hbound).symm,?_,?_,hlow,hdiv⟩
  · rwa [he]
  · rw [he]
    exact hn _ hmem

theorem endpoint_grid_at (hn : ∀ i ∈ I, i ≤ n) (hm : Opposite p I f m)
    (hN : endSize p I f N) (hl : Leading p N I f i d) :
    Index p i d / p + i / p ≤ n / p + m / p + tailWt p d := by
  obtain ⟨a,b,hd,_,ha,hb,_⟩ := endpoint_split_at hn hm hN hl
  have hp := (Fact.out : p.Prime).pos
  have hn' : (i+p*a)/p ≤ n/p := Nat.div_le_div_right ha
  have hm' : (i+p*b)/p ≤ m/p := Nat.div_le_div_right hb
  rw [Nat.add_mul_div_left _ _ hp] at hn' hm'
  rw [Index,Nat.add_mul_div_left _ _ hp,end_wt_split,hd]
  omega

theorem endpoint_grid (hn : ∀ i ∈ I, i ≤ n) (hm : Opposite p I f m) :
    ∀ᶠ N : ℕ in atTop, ∀ i d, Leading p N I f i d →
      Index p i d / p + i / p ≤ n / p + m / p + tailWt p d := by
  exact (endSize_eventually p I f).mono fun _ hN _ _ hl => endpoint_grid_at hn hm hN hl

end ABCHeight.WittArc
