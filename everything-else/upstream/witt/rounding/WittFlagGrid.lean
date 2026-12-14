import WittFlagPivot
import WittEndEquality
import WittEndResidue

/-!
# Sharp top degree with separate integral allowances

Every term of a nonzero layer belongs to a residue class that is visible
in the two endpoint bounds. The index of the smallest member on the
leading face of this class has the same residue. The two degree budgets
can therefore be rounded down separately after subtraction of that residue.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial Filter

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m : ℕ} {Q R : MP k} {z : Exp}

/-- No nonzero layer vanishes identically in the chart. -/
theorem chart_nonempty (hQ : ∀ e ∈ Q.support, Fits (h+1) e) (hz : z ∈ Q.support) :
    (chart p h Q (wt p z)).support.Nonempty := by
  let i := wt p z
  let A := layer p Q i
  have hs : ∀ e ∈ A.support, Fits (h+1) e :=
    fun e he => hQ _ ((mem_layer _ _ _ _).mp he).1
  have hw : ∀ e ∈ A.support, wt p e = i :=
    fun e he => ((mem_layer _ _ _ _).mp he).2
  obtain ⟨Z,hZ⟩ := boundary_witness hs hw ((mem_layer _ _ _ _).mpr ⟨hz,rfl⟩)
  by_contra ht
  have hempty : (chart p h Q i).support = ∅ := not_nonempty_iff_eq_empty.mp ht
  have hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ 0 :=
    fun e he => False.elim (ht ⟨e,he⟩)
  have hlo := index_floor hQ hd hz rfl
  have ht0 : p^h * z h = 0 := by
    by_contra! hne
    exact (Nat.not_lt_of_ge hlo) (Nat.mul_pos (Nat.succ_pos h) (Nat.pos_of_ne_zero hne))
  have hz0 : rowPoly (plane h A Z) (h+1) ((h+1)*i) = 0 := by
    apply Polynomial.funext
    intro x
    rw [row_eval,eval_zero]
    simpa only [Nat.zero_le,ite_true,Nat.sub_zero,profileFun,initial,selectTerms,hempty,
      filter_empty,sum_empty,map_zero] using (curve_order hQ hd Z x).2
  apply hZ
  rw [ht0,Nat.sub_zero,← row_boundary _ (h+1),hz0,coeff_zero]

/-- Every separated leading index satisfies the unrounded lower bounds. -/
lemma flag_lower {D i B K : ℕ} (htop : (h+1)*K ≤ D)
    (hpiv : D+(h+1)*B ≤ (h+1)*i) : K+B ≤ i := by
  apply (mul_le_mul_iff_right₀ (Nat.succ_pos h)).mp
  rw [mul_add]
  exact (Nat.add_le_add_right htop _).trans hpiv

def residueIndex (p : ℕ) (Q : MP k) (z : Exp) :=
  (weights p Q).filter fun i => i%p = z 0%p

/-- All information needed from the choice of a leading pair. -/
structure Flag (p : ℕ) [Fact p.Prime] [CharP k p] (h n m : ℕ) (Q : MP k) (z : Exp)
    (N i : ℕ) (d : Exp) : Prop where
  fits : ∀ e ∈ Q.support, Fits (h+1) e
  small : ∀ i ∈ residueIndex p Q z, i ≤ n
  other : Opposite p (residueIndex p Q z) (chart p h Q) m
  lead : Leading p N (residueIndex p Q z) (chart p h Q) i d
  endSize : endSize p (residueIndex p Q z) (chart p h Q) N
  tailSize : tailSize p (residueIndex p Q z) (chart p h Q) N
  lower : (h+1)*(p^h * z h) ≤ Index p i d

theorem flag_exists (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support) :
    ∃ N i d, Flag p h n m Q z N i d := by
  let I := residueIndex p Q z
  let f := chart p h Q
  have hw : ∀ i ∈ I, i ≤ n := fun i hi => weights_le hn i (mem_filter.mp hi).1
  have ho : Opposite p I f m := (chart_opposite hQ hm he).residue (z 0%p)
  have hi : wt p z ∈ I := mem_filter.mpr ⟨mem_image_of_mem _ hz,wt_mod p z⟩
  obtain ⟨a,ha⟩ := chart_nonempty (p := p) hQ hz
  have hl := leading_eventually (I := I) (f := f) p ⟨wt p z,a,hi,ha⟩
  obtain ⟨N,⟨i,d,hlead⟩,hend,htail⟩ :=
    (hl.and ((endSize_eventually p I f).and (tailSize_eventually p I f))).exists
  refine ⟨N,i,d,hQ,hw,ho,hlead,hend,htail,?_⟩
  exact index_floor hQ (fun e he' => (hlead.2 _ e ⟨hi,he'⟩).1) hz rfl

variable {N i : ℕ} {d : Exp}

omit [Infinite k] in
lemma Flag.residue (F : Flag p h n m Q z N i d) : i%p = z 0%p :=
  (mem_filter.mp F.lead.1.1).2

lemma Flag.leIndex (F : Flag p h n m Q z N i d) :
    p^h*z h+p*tailWt p d ≤ i :=
  flag_lower F.lower (F.lead.pivot F.tailSize F.fits).1

lemma Flag.witness (F : Flag p h n m Q z N i d) {K : ℕ} (hK : p*K ≤ p^h*z h) :
    ∃ a b : ℕ, K ≤ a ∧ K ≤ b ∧ (h+2)*K ≤ a+b ∧
      z 0%p+p*a ≤ n ∧ z 0%p+p*b ≤ m := by
  obtain ⟨a,b,hd,_,ha,hb,_⟩ := endpoint_split_at F.small F.other F.endSize F.lead
  have hp := (Fact.out : p.Prime).pos
  have h1 : (h+1)*K ≤ Index p i d / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_assoc,mul_comm K p]
    exact (Nat.mul_le_mul_left _ hK).trans F.lower
  have h2 : K + tailWt p d ≤ i/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm,mul_add]
    exact (Nat.add_le_add_right hK _).trans F.leIndex
  rw [Index,Nat.add_mul_div_left _ _ hp,end_wt_split,hd] at h1
  refine ⟨i/p+a,i/p+b,by omega,by omega,?_,?_,?_⟩
  · rw [show h+2 = (h+1)+1 from rfl,add_mul,one_mul]
    omega
  · rwa [← F.residue,mul_add,← add_assoc,Nat.mod_add_div]
  · rwa [← F.residue,mul_add,← add_assoc,Nat.mod_add_div]

/-- The non-leading residue of a term is paid on both sides, and the two
remaining degrees are rounded down separately. -/
theorem sharp_residue (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support)
    (hh : 0 < h) :
    let r := z 0 % p
    let K := p^(h-1)*z h
    r+p*K ≤ n ∧ r+p*K ≤ m ∧
    (h+2)*K ≤ (n-r)/p + (m-r)/p ∧
    (h+2)*(p^h*z h) + 2*r ≤ n+m := by
  obtain ⟨N,i,d,F⟩ := flag_exists hQ hn hm he hz
  let K := p^(h-1)*z h
  have hK : p*K = p^h*z h := by
    unfold K
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
  obtain ⟨a,b,ha,hb,hc,hn',hm'⟩ := F.witness hK.le
  have hp := (Fact.out : p.Prime).pos
  dsimp only
  refine ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left p ha) _).trans hn',
    (Nat.add_le_add_left (Nat.mul_le_mul_left p hb) _).trans hm',?_,?_⟩
  · refine hc.trans (Nat.add_le_add ?_ ?_)
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm]
      omega
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm]
      omega
  · have hh' := Nat.mul_le_mul_left p hc
    rw [mul_add,mul_left_comm,hK] at hh'
    omega

end ABCHeight.WittArc
