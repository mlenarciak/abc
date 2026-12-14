import ABCHeight.Interpolation.Iterate

/-!
# Unisolvent samples by elementary elimination

For any finite independent family of scalar functions, choose the
same number of sample points and solve every interpolation problem
on the rows. No hypothesis on the cardinality of the domain is needed.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset
open scoped Classical

variable {K T : Type*} [Field K]

def FreeRows (s : Finset ℕ) (g : ℕ → T → K) : Prop :=
  ∀ a : ℕ → K, (∀ x, ∑ i ∈ s, a i * g i x = 0) → ∀ i ∈ s, a i = 0

private lemma FreeRows.nonzero {s : Finset ℕ} {g : ℕ → T → K} (hg : FreeRows s g)
    {i : ℕ} (hi : i ∈ s) : ∃ t, g i t ≠ 0 := by
  by_contra! h
  have hc := hg (fun j => if j = i then 1 else 0)
    (fun t => sum_eq_zero fun j _ => by by_cases hj : j = i <;> simp [hj,h]) i hi
  simp at hc

private lemma FreeRows.eliminate {s : Finset ℕ} {i : ℕ} {g : ℕ → T → K}
    (hi : i ∉ s) (hg : FreeRows (insert i s) g) (f : ℕ → K) :
    FreeRows s (fun j t => g j t - f j * g i t) := by
  intro a ha j hj
  let B := ∑ l ∈ s, a l * f l
  let b := Function.update a i (-B)
  have he (l : ℕ) (hl : l ∈ s) : b l = a l :=
    Function.update_of_ne (by rintro rfl; exact hi hl) _ _
  have hb (t : T) : ∑ l ∈ insert i s, b l * g l t = 0 := by
    rw [sum_insert hi, show b i = -B from Function.update_self _ _ _, neg_mul]
    rw [sum_congr rfl (show ∀ l ∈ s, b l * g l t = a l * g l t from
      fun l hl => by rw [he _ hl]), add_comm, ← sub_eq_add_neg]
    unfold B
    rw [sum_mul, ← sum_sub_distrib]
    convert ha t using 1
    refine sum_congr rfl fun l _ => ?_
    ring
  exact (he _ hj).symm.trans (hg b hb _ (mem_insert_of_mem hj))

/-- Select square unisolvent samples and an explicit right inverse. -/
theorem FreeRows.sample [Nonempty T] {s : Finset ℕ} {g : ℕ → T → K}
    (hg : FreeRows s g) :
    ∃ x : ℕ → T, ∀ b : ℕ → K, ∃ d : ℕ → K,
      ∀ i ∈ s, ∑ j ∈ range s.card, g i (x j) * d j = b i := by
  induction s using Finset.induction_on generalizing g with
  | empty => exact ⟨fun _ => Classical.arbitrary _,fun _ => ⟨0,fun _ h => (notMem_empty _ h).elim⟩⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht⟩ := hg.nonzero (mem_insert_self i s)
    let f := fun j => g j t / g i t
    obtain ⟨x,hx⟩ := ih (hg.eliminate hi f)
    let x' := Function.update x s.card t
    refine ⟨x',fun b => ?_⟩
    obtain ⟨d,hd⟩ := hx (fun j => b j - f j * b i)
    let S (l : ℕ) := ∑ j ∈ range s.card, g l (x j) * d j
    let D := (b i - S i) / g i t
    let d' := Function.update d s.card D
    refine ⟨d',fun l hl => ?_⟩
    rw [card_insert_of_notMem hi, sum_range_succ, show x' s.card = t from
      Function.update_self _ _ _, show d' s.card = D from Function.update_self _ _ _]
    have he : ∑ j ∈ range s.card, g l (x' j) * d' j = S l := by
      refine sum_congr rfl fun j hj => ?_
      simp [x',d', (mem_range.mp hj).ne]
    rw [he]
    rcases mem_insert.mp hl with rfl | hl
    · unfold D
      rw [mul_div_cancel₀ _ ht]
      ring
    have H := hd l hl
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at H
    change S l - f l * S i = b l - f l * b i at H
    have heq : g l t * D = f l * (b i - S i) := by
      unfold D f
      ring
    rw [heq]
    rw [mul_sub]
    rw [show S l + (f l * b i - f l * S i) = S l - f l * S i + f l * b i by ring, H, sub_add_cancel]

theorem FreeRows.columns [Nonempty T] {s : Finset ℕ} {g : ℕ → T → K}
    (hg : FreeRows s g) :
    ∃ (x : ℕ → T) (A : ℕ → ℕ → K), ∀ i ∈ s, ∀ m,
      ∑ j ∈ range s.card, g i (x j) * A j m = if i = m then 1 else 0 := by
  obtain ⟨x,hx⟩ := hg.sample
  choose D hD using hx
  exact ⟨x, fun j m => D (fun i => if i = m then 1 else 0) j, fun i hi m => hD _ i hi⟩

end ABCHeight.Interpolation
