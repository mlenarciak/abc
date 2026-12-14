import WittMeshScale

/-! # Cost of the two presentations of a split coordinate -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset Polynomial
variable {p n m L : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [Infinite k]
    {U V : WittVector p (MP k)}

lemma Small.mul (H : Small L n U) (K : Small L m V) : Small L (n+m) (U*V) := by
  apply Small.of_reverse
  · intro v
    have hu := H.cut_eq v
    have hv := K.cut_eq v
    unfold readAt at *
    rw [map_mul,map_mul,hu,hv]
  · intro v
    obtain ⟨A,hA⟩ := H.reverse v
    obtain ⟨B,hB⟩ := K.reverse v
    refine ⟨A*B,fun t ht => ?_⟩
    rw [map_mul,hA t ht,hB t ht,pow_add,map_mul]
    unfold readAt
    rw [map_mul]
    ring

lemma Small.nat (r : ℕ) : Small L 0 (r : WittVector p (MP k)) := by
  apply Small.of_reverse
  · intro v
    simp [readAt]
  · intro v
    refine ⟨r,fun t _ => ?_⟩
    simp [readAt]

lemma Small.pow (H : Small L n U) (r : ℕ) : Small L (n*r) (U^r) := by
  induction r with
  | zero => simpa using (Small.nat (L := L) (p := p) (k := k) 1)
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul H

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Small.truncate (H : Small L n U) (b : ℕ) : Small L n (init b U) := by
  intro j
  rw [coeff_init]
  split
  · exact H j
  · exact Box.zero _ _

lemma Small.head (H : Small L n U) (b : ℕ) : Small L n (Mesh.head b U) :=
  (H.neg.truncate b).neg

lemma Small.partial (H : Small L 1 U) (b : ℕ) : Small L b (partialSum b U) := by
  induction b with
  | zero =>
    simp only [partialSum,range_zero,sum_empty]
    simpa using (Small.nat (L := L) (p := p) (k := k) 0)
  | succ b ih =>
    rw [partialSum,sum_range_succ]
    apply (ih.mono (Nat.le_succ b)).add
    simpa only [zero_mul,zero_add,one_mul] using
      ((Small.nat (L := L) (k := k) (p := p) p).pow b).mul (H.neg.pow (b+1))

lemma Small.left (H : Small L 1 U) (b : ℕ) : Small L (b+1) (left b U) := by
  apply (H.mono (by omega : 1 ≤ b+1)).add
  simpa only [zero_add,Nat.add_comm 1 b] using
    ((Small.nat p).mul H).mul ((H.partial b).head b)

lemma Small.right (H : Small L 1 U) (a b : ℕ) : Small L (a+1) (right a b U) := by
  apply (H.neg.mono (by omega : 1 ≤ a+1)).sub
  simpa only [zero_add] using
    ((Small.nat p).mul (H.partial a)).mul (H.sub (H.head b))

end ABCHeight.WittArc.Mesh
