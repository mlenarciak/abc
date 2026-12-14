import WittFlagGrid

/-!
# Removing the lowest-coordinate residue

The degree pair can be rounded first. The selected part of the polynomial
has a common power of coordinate zero. Its quotient only uses weights
divisible by p, and the same chart shifts its layer labels by the removed
power because the normalized coordinate zero is 1.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial

variable {k : Type*} [Field k] {p r h : ℕ} {Q P : MP k} {z : Exp}

lemma wt_add (p : ℕ) (u v : Exp) : wt p (u+v) = wt p u + wt p v := by
  unfold wt
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

lemma wt_shift (p r : ℕ) (z : Exp) : wt p (Finsupp.single 0 r + z) = r + wt p z := by
  rw [wt_add]
  congr 1
  simp [wt]

def Stripped (p r : ℕ) (Q P : MP k) : Prop :=
  X 0 ^ r * P = selectTerms Q (Q.support.filter fun e => wt p e % p = r)

lemma strip_exists (p r : ℕ) (Q : MP k) : ∃ P, Stripped p r Q P := by
  have hd : (X 0 ^ r : MP k) ∣ selectTerms Q (Q.support.filter fun e => wt p e % p = r) := by
    unfold selectTerms
    apply Finset.dvd_sum
    intro e he
    have hr := (mem_filter.mp he).2
    rw [wt_mod] at hr
    have hle : Finsupp.single 0 r ≤ e :=
      Finsupp.single_le_iff.mpr (hr ▸ Nat.mod_le _ _)
    refine ⟨monomial (e - Finsupp.single 0 r) (Q.coeff e),?_⟩
    rw [X_pow_eq_monomial,monomial_mul_monomial,add_tsub_cancel_of_le hle,one_mul]
  obtain ⟨P,hP⟩ := hd
  exact ⟨P,hP.symm⟩

lemma Stripped.mem (H : Stripped p r Q P) (d : Exp) :
    d ∈ P.support ↔ Finsupp.single 0 r + d ∈ Q.support ∧
      wt p (Finsupp.single 0 r + d) % p = r := by
  let e := Finsupp.single 0 r + d
  have he : d ∈ P.support ↔ e ∈ (X 0 ^ r * P).support := by
    rw [mem_support_iff,mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
  rw [he,show X 0 ^ r * P = _ from H,mem_selectTerms,mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h,h.1⟩⟩

lemma Stripped.lift (H : Stripped p r Q P) (hz : z ∈ Q.support) (hr : wt p z%p = r) :
    ∃ d ∈ P.support, z = Finsupp.single 0 r + d := by
  have ht := hr
  rw [wt_mod] at ht
  have hle : Finsupp.single 0 r ≤ z :=
    Finsupp.single_le_iff.mpr (ht ▸ Nat.mod_le _ _)
  have he := add_tsub_cancel_of_le hle
  exact ⟨_,(H.mem _).mpr (by rw [he]; exact ⟨hz,hr⟩),he.symm⟩

lemma Stripped.fits (H : Stripped p r Q P)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e) :
    ∀ e ∈ P.support, Fits (h+1) e := by
  intro e he j hj
  apply hQ _ ((H.mem e).mp he).1 j
  rw [Finsupp.mem_support_iff,Finsupp.add_apply]
  have hj' := Finsupp.mem_support_iff.mp hj
  omega

lemma Stripped.coeff (H : Stripped p r Q P) (d : Exp)
    (hr : (r+wt p d)%p = r) : P.coeff d = Q.coeff (Finsupp.single 0 r + d) := by
  rw [show P.coeff d = (X 0^r * P).coeff (Finsupp.single 0 r + d) by
    rw [X_pow_eq_monomial,coeff_monomial_mul,one_mul]]
  rw [show X 0^r * P = _ from H,coeff_selectTerms]
  simp only [mem_filter,wt_shift,hr,and_true]
  split
  · rfl
  · next hn => exact (notMem_support_iff.mp (fun h => hn h)).symm

lemma coeff_layer (p i : ℕ) (Q : MP k) (d : Exp) :
    (layer p Q i).coeff d = if wt p d = i then Q.coeff d else 0 := by
  rw [layer,coeff_selectTerms]
  simp only [mem_filter]
  by_cases hd : d ∈ Q.support
  · simp [hd]
  · simp [hd,notMem_support_iff.mp hd]

lemma Stripped.layer_eq (H : Stripped p r Q P) (i : ℕ) (hi : (r+i)%p = r) :
    layer p Q (r+i) = X 0^r * layer p P i := by
  ext d
  rw [coeff_layer,X_pow_eq_monomial,coeff_monomial_mul']
  by_cases hd : wt p d = r+i
  · have hr' : wt p d%p = r := by rw [hd,hi]
    rw [wt_mod] at hr'
    have hle : Finsupp.single 0 r ≤ d :=
      Finsupp.single_le_iff.mpr (hr' ▸ Nat.mod_le _ _)
    have hw : wt p (d-Finsupp.single 0 r) = i := by
      apply Nat.add_left_cancel (n := r)
      rw [← wt_shift,add_tsub_cancel_of_le hle,hd]
    rw [ite_eq_left hd,ite_eq_left hle,one_mul,coeff_layer,ite_eq_left hw,
      H.coeff _ (by rw [hw,hi]),add_tsub_cancel_of_le hle]
  · rw [ite_eq_right hd]
    split
    · next hle =>
      rw [one_mul,coeff_layer,ite_eq_right]
      intro he
      apply hd
      rw [← he,← wt_shift,add_tsub_cancel_of_le hle]
    · rfl

lemma Stripped.pushIndex (H : Stripped p r Q P) {i : ℕ} (hi : i ∈ weights p P) :
    r+i ∈ weights p Q ∧ (r+i)%p = r := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  rw [← wt_shift]
  exact ⟨mem_image_of_mem _ ((H.mem _).mp he).1,((H.mem _).mp he).2⟩

lemma Stripped.weights_eq (H : Stripped p r Q P) :
    (weights p Q).filter (fun i => i%p = r) = (weights p P).image (fun i => r+i) := by
  ext i
  rw [mem_filter]
  constructor
  · intro hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi.1
    obtain ⟨e,he,heq⟩ := H.lift hd hi.2
    exact mem_image.mpr ⟨wt p e,mem_image_of_mem _ he,by rw [heq,wt_shift]⟩
  · intro hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    exact H.pushIndex hl

lemma Stripped.mod_zero (H : Stripped p r Q P) {i : ℕ} (hi : i ∈ weights p P) :
    i % p = 0 := by
  obtain ⟨_,hr⟩ := H.pushIndex hi
  have he := Nat.mod_add_div (r+i) p
  rw [hr] at he
  have he' : i = p*((r+i)/p) := by omega
  exact Nat.mod_eq_zero_of_dvd ⟨_,he'⟩

variable [Fact p.Prime] [CharP k p]

lemma Stripped.chart_eq (H : Stripped p r Q P) (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    {i : ℕ} (hi : i ∈ weights p P) (W : WittVector p k) :
    MvPolynomial.eval W.coeff (chart p h Q (r+i)) =
      MvPolynomial.eval W.coeff (chart p h P i) := by
  rw [chart_eval hQ,chart_eval (H.fits hQ),H.layer_eq i (H.pushIndex hi).2,map_mul,
    map_pow,eval_X,B_zero,one_pow,one_mul]

end ABCHeight.WittArc
