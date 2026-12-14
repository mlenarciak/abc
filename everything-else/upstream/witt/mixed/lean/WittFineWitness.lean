import WittFineOpposite

/-! # A witness in a prescribed index class modulo p² -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Fine

open Finset
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m : ℕ} {Q R : MP k} {a z : Exp}

lemma flag_of_opposite (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : Opposite p (weights p Q) (chart p h Q) m) (hz : z ∈ Q.support) :
    ∃ N i d, Flag p h n m Q z N i d := by
  let I := residueIndex p Q z
  let f := chart p h Q
  have hw : ∀ i ∈ I, i ≤ n := fun i hi => weights_le hn i (mem_filter.mp hi).1
  have ho : Opposite p I f m := hm.residue (z 0%p)
  have hi : wt p z ∈ I := mem_filter.mpr ⟨mem_image_of_mem _ hz,wt_mod p z⟩
  obtain ⟨a,ha⟩ := chart_nonempty (p := p) hQ hz
  have hl := leading_eventually (I := I) (f := f) p ⟨wt p z,a,hi,ha⟩
  obtain ⟨N,⟨i,d,hlead⟩,hend,htail⟩ :=
    (hl.and ((endSize_eventually p I f).and (tailSize_eventually p I f))).exists
  refine ⟨N,i,d,hQ,hw,ho,hlead,hend,htail,?_⟩
  exact index_floor hQ (fun e he' => (hlead.2 _ e ⟨hi,he'⟩).1) hz rfl

theorem witness_mod_sq (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R)
    (B : Bound a Q) (hz : z ∈ Q.support) (hv : Visible p Q z) :
    ∃ e : Exp, toColex e ≤ toColex a ∧ energy p z ≤ energy p e ∧
      energy p e ≡ energy p z [MOD p^2] ∧ wt p e % p = z 0 % p ∧
      wt p e ≤ n ∧ wt p e ≤ m ∧ wt p e + energy p e ≤ n+m := by
  let r := energy p z % p^2
  let A := selectA p r Q
  have hA : ∀ t ∈ A.support, t ∈ Q.support :=
    fun t ht => ((selectA_mem ..).mp ht).1
  have hs : z ∈ A.support := (selectA_mem ..).mpr ⟨hz,rfl⟩
  have hf : ∀ t ∈ A.support, Fits (h+1) t := fun t ht => hQ t (hA t ht)
  have hw : ∀ t ∈ A.support, wt p t ≤ n := fun t ht => hn t (hA t ht)
  have hb : Bound a A := fun t ht => B t (hA t ht)
  have ho := opposite_select (chart_opposite hQ hm he) r
  obtain ⟨N,i,d,F⟩ := flag_of_opposite hf hw ho hs
  obtain ⟨e,hl,ha,hu,hn',hm',hc⟩ := charge F hb
  have hi : Index p i d % p^2 = r := by
    have hh := F.lead.1.2
    rw [MvPolynomial.mem_support_iff,chart_selectA] at hh
    by_contra ht
    exact hh (ite_eq_right ht)
  refine ⟨e,hl,(visible_floor F hs (selectA_visible hv)).trans_eq ha.symm,?_,?_,hn',hm',hc⟩
  · rw [ha]
    exact hi
  · rw [← F.residue,← hu,Nat.add_mul_mod_self_left]

end ABCHeight.InverseWitt.Mixed.Fine
