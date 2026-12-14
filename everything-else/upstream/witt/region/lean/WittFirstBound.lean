import WittFirstStair
import WittStretchGap
import WittExactRound

/-!
# Any strict improvement on the opposite side has an integral cost

Use the last point of the selected face and the very last binomial
coefficient. The resulting plane lies above the entire lower-slot capacity
until a sharp threshold on the original degree.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i : ℕ} {Q R : MP k} {z d : Exp}

lemma Flag.first_le (F : Flag p h n m Q z N i d)
    (hh : 0 < h) (hd : p ∣ i) (gap : StretchGapAt k p h Q z N)
    (hm : m < (h+1)*(p^h*z h)) :
    p^h + (Index p i d - (h+1)*(p^h*z h)) ≤ lowerCapacity p h (n-p^h*z h) := by
  let T := tailWt p d
  have hp := (Fact.out : p.Prime).pos
  have hi : p^h*z h + p*T ≤ i := F.leIndex
  have hl := F.lower
  have hk : p ∣ p^h*z h := dvd_mul_of_dvd_left (dvd_pow_self p hh.ne') _
  obtain ⟨x,hx⟩ : p ∣ i-(p^h*z h+p*T) :=
    Nat.dvd_sub hd (dvd_add hk (dvd_mul_right _ _))
  obtain ⟨y,hy⟩ : p ∣ Index p i d-(h+1)*(p^h*z h) :=
    Nat.dvd_sub (dvd_add hd (dvd_mul_right _ _)) (dvd_mul_of_dvd_right hk _)
  have he : i = p^h*z h+p*T+p*x := by omega
  have he' : Index p i d = (h+1)*(p^h*z h)+p*y := by omega
  let I := residueIndex p Q z
  let f := chart p h Q
  have hf : (⟨i,d⟩ : EndTerm) ∈ endFace p N I f i d :=
    endFace_mem.mpr ⟨⟨F.lead.1,rfl⟩,rfl⟩
  obtain ⟨u,hu,hmin⟩ := (endFace p N I f i d).exists_min_image
    (fun u => u.2 0) ⟨_,hf⟩
  have hdiv := F.lead.endFactor_dvd hmin
  have hlow := (natDegree_le_of_dvd hdiv F.lead.endPoly_ne).trans
    (F.lead.endPoly_upper F.other F.endSize)
  rw [endFactor_degree] at hlow
  have hidx := (endFace_mem.mp hu).1.2
  have ht := (F.lead.endFace_data hu).2.1
  have hs := (F.lead.face_index hu).1
  have hu' := F.small u.1 (endFace_mem.mp hu).1.1.1
  have hb : ¬ p ∣ T.choose T := by rw [Nat.choose_self]; exact (Fact.out : p.Prime).not_dvd_one
  obtain ⟨e,hw,hw'⟩ := gap F hh he he' u hu T hb
  have hU : u.1 = p^h*z h + p*(x + deltaFace d u + T) := by
    rw [hs,he,mul_add p (_+_),mul_add p x]
    omega
  have hD : Index p i d < (h+1)*(p^h*z h) + p*(x + deltaFace d u + T) := by
    rw [Index,end_wt_split,ht,mul_add] at hidx
    unfold T at *
    omega
  have hst : stairWt p h e + Index p i d =
      (h+1)*(p^h*z h + p*(x + deltaFace d u + T)) := by
    rw [mul_add (h+1)]
    omega
  exact (first_stair hw hst hl hD).trans (lowerCapacity_mono p h (by omega))

theorem first_capacity (hh : 0 < h) (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support)
    (hcut : m-z 0%p < (h+1)*(p^h*z h)) :
    p^h ≤ lowerCapacity p h (n-z 0%p-p^h*z h) := by
  let r := z 0%p
  obtain ⟨P,H⟩ := strip_exists p r Q
  obtain ⟨y,hy,hy'⟩ := H.lift hz (wt_mod p z)
  have htop : y h = z h := by
    rw [hy',Finsupp.add_apply,Finsupp.single_eq_of_ne hh.ne',zero_add]
  have hw : ∀ i ∈ weights p P, i ≤ p*((n-r)/p) :=
    fun i hi => round_allowance (H.mod_zero hi) (weights_le hn (r+i) (H.pushIndex hi).1)
  have ho := H.other hQ (chart_opposite hQ hm he)
  obtain ⟨N,i,d,F,G⟩ := flag_with_stretch (H.fits hQ) hw ho hy
    (stretchGap_eventually h P y)
  have hd : p ∣ i := Nat.dvd_of_mod_eq_zero (H.mod_zero (mem_filter.mp F.lead.1.1).1)
  rw [← htop] at hcut ⊢
  have hc := (Nat.mul_div_le (m-r) p).trans_lt hcut
  have hx := F.first_le hh hd G hc
  exact ((Nat.le_add_right _ _).trans hx).trans
    (lowerCapacity_mono p h (Nat.sub_le_sub_right (Nat.mul_div_le (n-r) p) _))

end ABCHeight.WittArc
