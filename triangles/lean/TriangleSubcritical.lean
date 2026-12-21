import TriangleSums

/-!
A finite version of the counting transfer at every positive exponent.
The threshold in the effective error depends only on the exponent gap.
-/

namespace TriangleCount

open SharpTriangle
open UniqueFactorizationMonoid
open scoped Classical

variable {m n p q X : ℕ} {t u : ℝ}

noncomputable def cutoff (t u : ℝ) : ℕ := ⌈(2:ℝ)^((u-t)⁻¹)⌉₊

theorem Dual.select_large (h : Dual m n p q) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (ht : 0 < t) (hu : t < u)
    (hw : cutoff t u < W m n) (hbad : Small t (x m n) (y m n)) :
    Small u n (m+n) ∨ Small u q (p+q) := by
  have he : n+(m+n)=c m n := by unfold c; omega
  have he' : q+(p+q)=c p q := by unfold c; omega
  unfold Small
  rw [he,he']
  by_contra! hno
  have hrad : (radical (M m n):ℕ) < (W m n:ℝ)^t := hbad
  have hs : (3:ℝ)*(W m n:ℝ) ≤ 2*((c m n:ℝ)*c p q) := by exact_mod_cast h.sums
  have hw' : 0 < (W m n:ℝ) := by exact_mod_cast (show 0 < W m n by omega)
  have hc' : (2:ℝ) ≤ (W m n:ℝ)^(u-t) := by
    have H := Nat.le_ceil ((2:ℝ)^((u-t)⁻¹))
    have K : (cutoff t u:ℝ) ≤ (W m n:ℝ) := by exact_mod_cast hw.le
    have h₁ := Real.rpow_le_rpow (by positivity) (H.trans K) (sub_nonneg.mpr hu.le)
    rwa [Real.rpow_inv_rpow (by norm_num) (sub_pos.mpr hu).ne'] at h₁
  apply lt_irrefl (2*(radical (M m n):ℕ) : ℝ)
  calc
    _ < 2*(W m n:ℝ)^t := mul_lt_mul_of_pos_left hrad (by norm_num)
    _ ≤ (W m n:ℝ)^(u-t)*(W m n:ℝ)^t := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = (W m n:ℝ)^u := by rw [← Real.rpow_add hw', sub_add_cancel]
    _ ≤ ((c m n:ℝ)*c p q)^u := Real.rpow_le_rpow hw'.le (by linarith only [hs,hw'])
        (ht.trans hu).le
    _ = (c m n:ℝ)^u*(c p q:ℝ)^u := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (radical (G m n):ℕ) * ((radical (G p q):ℕ):ℝ) :=
      mul_le_mul hno.1 hno.2 (by positivity) (by positivity)
    _ = _ := by exact_mod_cast h.radicals hm hn hc

private theorem mem_short_sums (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (hw : W m n ≤ X) (h : Small t n (m+n)) :
    (n,m+n) ∈ sums t (Nat.sqrt (4*X)) := by
  have hh : n+(m+n) ≤ Nat.sqrt (4*X) := by
    rw [show n+(m+n)=c m n by unfold c; omega,Nat.le_sqrt,← sq]
    exact (short hc).trans (Nat.mul_le_mul_left _ hw)
  simp only [sums,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨⟨by omega,by omega⟩,hn,by omega,(Nat.coprime_add_self_left.mpr hc).symm,hh,h⟩

theorem subset_with_cutoff (ht : 0 < t) (hu : t < u) (X : ℕ) :
    exceptions t X ⊆ (sums u (Nat.sqrt (4*X))).image output ∪ exceptions t (cutoff t u) := by
  rintro ⟨A,B⟩ h
  simp only [exceptions,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
  obtain ⟨_,hA,hAB,hc,hw,hbad,k,he⟩ := h
  apply Finset.mem_union.mpr
  by_cases small : A+B ≤ cutoff t u
  · right
    simp only [exceptions,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨by omega,by omega⟩,hA,hAB,hc,small,hbad,k,he⟩
  left
  obtain ⟨m,n,hm,hn,hmn,rx,ry⟩ := parametrize hA (by omega) hc he
  subst A B
  obtain ⟨p,q,h⟩ := dual hm hn hmn
  rcases h.select_large hm hn hmn ht hu (lt_of_not_ge small) hbad with h₁|h₂
  · apply Finset.mem_image.mpr
    exact ⟨_,mem_short_sums hm hn hmn hw h₁,by
      simp only [output,Nat.add_sub_cancel,min_eq_left hAB,max_eq_right hAB]⟩
  · have hh : W p q ≤ X := h.height.trans_le hw
    apply Finset.mem_image.mpr
    exact ⟨_,mem_short_sums h.hp h.hq h.cp hh h₂,by
      simp only [output,Nat.add_sub_cancel,h.swap.1,h.swap.2,min_eq_right hAB,max_eq_left hAB]⟩

theorem count_with_cutoff (ht : 0 < t) (hu : t < u) (X : ℕ) :
    (exceptions t X).card ≤ (sums u (Nat.sqrt (4*X))).card + (exceptions t (cutoff t u)).card :=
  (Finset.card_le_card (subset_with_cutoff ht hu X)).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_right Finset.card_image_le _))

end TriangleCount

#print axioms TriangleCount.Dual.select_large
#print axioms TriangleCount.count_with_cutoff
