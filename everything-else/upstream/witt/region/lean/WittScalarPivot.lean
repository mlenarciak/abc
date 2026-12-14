import WittScalarFace

/-! # A capacity test and the distinguished face dichotomy -/

noncomputable section
namespace ABCHeight.WittArc.Scalar

open Finset Polynomial
variable {k : Type*} [Field k] [Infinite k] {p h j N i q v D : ℕ}
    [Fact p.Prime] [CharP k p] {I : Finset ℕ} {d : Exp} {Q : MP k}

omit [Fact p.Prime] in
lemma cap_all (p h : ℕ) (e : Exp) :
    (h+1)*wt p e ≤ stairWt p h e+lowerCapacity p (h+1) (wt p e) := by
  have ha := lowerCapacity_stair (p := p) (h := h) (e := e) (k := 0)
    (r := wt p e) (by simp)
  obtain ⟨c,hc⟩ := belowWt_split p h e
  have hr : wt p e % p^h ≤ belowWt p h e := by
    conv => lhs; rw [hc,Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  have ht := Nat.mod_add_div (wt p e) (p^h)
  rw [lowerCapacity,sum_range_succ,← lowerCapacity,add_mul,one_mul]
  omega

lemma above (hl : Leading p N I (chart p h Q) i d)
    (hN : tailSize p I (chart p h Q) N)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hc : lowerCapacity p (h+1) j < Index p i d) :
    j+p*tailWt p d < i := by
  obtain ⟨hb,R,hR⟩ := hl.pivot hN hQ
  obtain ⟨e,_,hwt,hst⟩ := plane_support hR
  have he := cap_all p h e
  by_contra! hbad
  have ha := lowerCapacity_mono p (h+1) (show wt p e ≤ j by omega)
  have ht := congrArg (fun x => (h+1)*x) hwt
  rw [mul_add (h+1) (wt p e)] at ht
  omega

lemma full_charge (hl : Leading p N I (chart p h Q) i d)
    (hm : Opposite p I (chart p h Q) v)
    (ht : endSize p I (chart p h Q) N)
    (hN : tailSize p I (chart p h Q) N)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (ha : Active I (chart p h Q) D 0)
    (hu : ∀ u : EndTerm, Active I (chart p h Q) u.1 u.2 → u = (⟨D,0⟩ : EndTerm) ∨ u.1 ≤ q)
    (hq : q < D) (hc : lowerCapacity p (h+1) j < D)
    (hj : j ≤ q) {s : ℕ} (hr : D ≤ p^s)
    (hbin : ¬ p ∣ (p^s-D+q).choose (q-j)) :
    D+j ≤ q+v := by
  have hid : D ≤ Index p i d := by
    simpa [Index,wt,Finsupp.sum] using (hl.2 _ _ ha).1
  have hbase := above hl hN hQ (hc.trans_le hid)
  by_cases hD : (⟨D,0⟩ : EndTerm) ∈ endFace p N I (chart p h Q) i d
  · apply detector hl hm ht hq hj hr hbin hD
    intro u hmem hne
    exact ⟨lt_of_lt_of_le (by omega) (hl.endFace_data hmem).1,
      (hu _ (endFace_mem.mp hmem).1.1).resolve_left hne⟩
  have hi : (⟨i,d⟩ : EndTerm) ∈ endFace p N I (chart p h Q) i d :=
    endFace_mem.mpr ⟨⟨hl.1,rfl⟩,rfl⟩
  obtain ⟨u,hmem,hmin⟩ := (endFace p N I (chart p h Q) i d).exists_min_image
    (fun u => u.2 0) ⟨_,hi⟩
  have hlow := (natDegree_le_of_dvd (hl.endFactor_dvd hmin) hl.endPoly_ne).trans
    (hl.endPoly_upper hm ht)
  rw [endFactor_degree] at hlow
  have hle := (hu u (endFace_mem.mp hmem).1.1).resolve_left (by
    intro he
    rw [he] at hmem
    exact hD hmem)
  have htt := (hl.endFace_data hmem).2.2
  omega

end ABCHeight.WittArc.Scalar
