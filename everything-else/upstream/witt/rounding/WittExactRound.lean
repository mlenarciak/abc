import WittExactFloor

/-!
# Simultaneous rounding from the constant multiplier for sufficiently large N
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial Filter
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m : ℕ} {Q R : MP k} {z : Exp}

lemma flag_with_stretch (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ i ∈ weights p Q, i ≤ n)
    (hm : Opposite p (weights p Q) (chart p h Q) m) (hz : z ∈ Q.support)
    (gap : ∀ᶠ N in atTop, StretchGapAt k p h Q z N) :
    ∃ N i d, Flag p h n m Q z N i d ∧ StretchGapAt k p h Q z N := by
  let I := residueIndex p Q z
  let f := chart p h Q
  have hw : ∀ i ∈ I, i ≤ n := fun i hi => hn i (mem_filter.mp hi).1
  have ho : Opposite p I f m := hm.residue (z 0%p)
  have hi : wt p z ∈ I := mem_filter.mpr ⟨mem_image_of_mem _ hz,wt_mod p z⟩
  obtain ⟨a,ha⟩ := chart_nonempty (p := p) hQ hz
  have hl := leading_eventually (I := I) (f := f) p ⟨wt p z,a,hi,ha⟩
  obtain ⟨N,hgap,⟨i,d,hlead⟩,hend,htail⟩ :=
    (gap.and (hl.and ((endSize_eventually p I f).and (tailSize_eventually p I f)))).exists
  refine ⟨N,i,d,⟨hQ,hw,ho,hlead,hend,htail,?_⟩,hgap⟩
  exact index_floor hQ (fun e he' => (hlead.2 _ e ⟨hi,he'⟩).1) hz rfl

theorem sharp_cut_of_stretch {j : ℕ} (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support)
    (hj : 0 < j) (hle : j ≤ h) (room : j ≤ p^(h-j))
    (gap : ∀ (P : MP k) (t : Exp), ∀ᶠ N in atTop, StretchGapAt k p h P t N) :
    (h+2)*(p^(h-j)*z h) ≤ (n-z 0%p)/p^j + (m-z 0%p)/p^j := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let r := z 0%p
  obtain ⟨P,H⟩ := strip_exists p r Q
  obtain ⟨y,hy,hy'⟩ := H.lift hz (wt_mod p z)
  have htop : y h = z h := by
    rw [hy',Finsupp.add_apply,Finsupp.single_eq_of_ne (show h ≠ 0 by omega),zero_add]
  have hw : ∀ i ∈ weights p P, i ≤ p*((n-r)/p) :=
    fun i hi => round_allowance (H.mod_zero hi) (weights_le hn (r+i) (H.pushIndex hi).1)
  have ho := H.other hQ (chart_opposite hQ hm he)
  obtain ⟨N,i,d,F,G⟩ := flag_with_stretch (H.fits hQ) hw ho hy (gap P y)
  have hd : p ∣ i := Nat.dvd_of_mod_eq_zero (H.mod_zero (mem_filter.mp F.lead.1.1).1)
  have hs := F.exact_le hle G room hd
  rwa [htop,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_succ'] at hs

end ABCHeight.WittArc
