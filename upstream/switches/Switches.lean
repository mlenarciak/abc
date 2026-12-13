import LargeQuotient
import TranscendentalTie

/-!
Select the last crossing by a finite maximum. No isolation
theorem for analytic functions or countability argument is needed.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real TwoNorms.Benchmark

def isSwitch (δ : ℝ) : Prop :=
  ∃ t u, globalBest δ t ∧ globalBest δ u ∧ supportSize t ≠ supportSize u

noncomputable def crossing (u t : RawTriple) : ℝ :=
  (log u.2.2 - log t.2.2) / (log (supportSize u) - log (supportSize t)) - 1

private theorem score_ge_cross {t u : RawTriple} (ht : Admissible t)
    (hu : Admissible u) (hd : supportSize t < supportSize u) (δ : ℝ) :
    ratio δ u ≤ ratio δ t ↔ crossing u t ≤ δ := by
  have hp : (0:ℝ) < supportSize t := by exact_mod_cast support_pos t
  have h := sub_pos.mpr (Real.log_lt_log hp (show (supportSize t:ℝ) < supportSize u by exact_mod_cast hd))
  rw [crossing, sub_le_iff_le_add, div_le_iff₀ h, add_comm δ, score_test hu ht]

private theorem score_le_cross {t u : RawTriple} (ht : Admissible t)
    (hu : Admissible u) (hd : supportSize t < supportSize u) (δ : ℝ) :
    ratio δ t ≤ ratio δ u ↔ δ ≤ crossing u t := by
  have hp : (0:ℝ) < supportSize t := by exact_mod_cast support_pos t
  have h := sub_pos.mpr (Real.log_lt_log hp (show (supportSize t:ℝ) < supportSize u by exact_mod_cast hd))
  rw [score_test ht hu, crossing, le_sub_iff_add_le, le_div_iff₀ h]
  constructor <;> intro e <;> linarith only [e]

private theorem smaller_stays {t u : RawTriple} {δ ε : ℝ} (he : δ ≤ ε)
    (ht : globalBest ε t) (hu : Admissible u) (h : supportSize u ≤ supportSize t) :
    ratio δ u ≤ ratio δ t := by
  have hp : (0:ℝ) < supportSize u := by exact_mod_cast support_pos u
  have hn := sub_nonpos.mpr (Real.log_le_log hp (show (supportSize u:ℝ) ≤ supportSize t by exact_mod_cast h))
  exact (score_test hu ht.1).mpr
    (((score_test hu ht.1).mp (ht.2 u hu)).trans (mul_le_mul_of_nonpos_right
      (add_le_add_right he _) hn))

theorem next_switch {ε : ℝ} (he : 0 < ε) {t : RawTriple}
    (ht : globalBest ε t) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ globalBest δ t ∧ ∃ u, globalBest δ u ∧
      supportSize t < supportSize u := by
  classical
  obtain ⟨α,ha,hae,v,hv,hv'⟩ := beats_height he t.2.2
  obtain ⟨w,hw⟩ := best_exists ha
  have hl : ratio α t < ratio α w :=
    (ratio_le_height ha.le).trans_lt (hv'.trans_le (hw.2 v hv))
  have hs : supportSize t < supportSize w := by
    exact lt_of_not_ge fun h => hl.not_ge (smaller_stays hae.le ht hw.1 h)
  let L := candidates (3^tower (smallest α))
  let S := L.toFinset.filter (fun z => supportSize t < supportSize z)
  have filter_iff (z : RawTriple) : z ∈ S ↔ z ∈ L ∧ supportSize t < supportSize z := by
    simp [S]
  have hwS : w ∈ S := (filter_iff w).mpr ⟨((one_list ha le_rfl).mp hw).1,hs⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image S (fun z => crossing z t) ⟨w,hwS⟩
  obtain ⟨huL,htu⟩ := (filter_iff u).mp hu
  have huu : Admissible u := (mem_candidates.mp huL).1
  let δ := crossing u t
  have hlo : α ≤ δ := ((score_le_cross ht.1 hw.1 hs α).mp hl.le).trans (hm w hwS)
  have hhi : δ ≤ ε := (score_ge_cross ht.1 huu htu ε).mp (ht.2 _ huu)
  have htδ : globalBest δ t := by
    apply (one_list ha hlo).mpr
    refine ⟨((one_list ha hae.le).mp ht).1,?_⟩
    intro z hz
    have hz' := (mem_candidates.mp hz).1
    rcases le_or_gt (supportSize z) (supportSize t) with h|h
    · exact smaller_stays hhi ht hz' h
    · exact (score_ge_cross ht.1 hz' h δ).mpr (hm z ((filter_iff z).mpr ⟨hz,h⟩))
  have htu' : ratio δ t ≤ ratio δ u := (score_le_cross ht.1 huu htu δ).mpr le_rfl
  exact ⟨δ,ha.trans_le hlo,hhi,htδ,u,⟨huu,fun z hz => (htδ.2 z hz).trans htu'⟩,htu⟩

theorem switch_transcendental {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (h : isSwitch δ) : Transcendental ℚ δ ∧ Transcendental ℚ (1+δ) := by
  obtain ⟨t,u,ht,hu,hdiff⟩ := h
  have tr := transcendental_tie hd hd' ht.1 hu.1 hdiff
    ((hu.2 _ ht.1).antisymm (ht.2 _ hu.1))
  refine ⟨tr,fun ha => tr ?_⟩
  simpa using ha.sub (isAlgebraic_one (R:=ℚ))

theorem switches_near_one {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ δ < 1 ∧ isSwitch δ ∧
      Transcendental ℚ δ ∧ Transcendental ℚ (1+δ) := by
  obtain ⟨r,hr,hlt⟩ := exists_between (lt_min he zero_lt_one)
  obtain ⟨t,ht⟩ := best_exists hr
  obtain ⟨δ,hd,hdl,ht',u,hu,hdiff⟩ := next_switch hr ht
  have hs : isSwitch δ := ⟨t,u,ht',hu,hdiff.ne⟩
  have hb := lt_min_iff.mp (hdl.trans_lt hlt)
  exact ⟨δ,hd,hb.1,hb.2,hs,switch_transcendental hd hb.2 hs⟩

theorem infinitely_many_switches :
    {δ : ℝ | 0 < δ ∧ δ < 1 ∧ isSwitch δ}.Infinite := by
  intro hf
  obtain ⟨x,hx,hx',_,hx'',_⟩ := switches_near_one zero_lt_one
  obtain ⟨δ,hδ,hm⟩ := Finset.exists_min_image hf.toFinset id
    ⟨x,hf.mem_toFinset.mpr ⟨hx,hx',hx''⟩⟩
  rw [hf.mem_toFinset] at hδ
  obtain ⟨y,hy,hy',hy'',hys,_⟩ := switches_near_one hδ.1
  exact hy'.not_ge (hm y (hf.mem_toFinset.mpr ⟨hy,hy'',hys⟩))

theorem locally_finite_switches {a : ℝ} (ha : 0 < a) :
    {δ : ℝ | a ≤ δ ∧ isSwitch δ}.Finite := by
  let L := (candidates (3^tower (smallest a))).toFinset
  refine ((L ×ˢ L).finite_toSet.image (fun z => crossing z.1 z.2)).subset ?_
  rintro δ ⟨hδ,t,u,ht,hu,hd⟩
  have inside {v : RawTriple} (hv : globalBest δ v) : v ∈ L :=
    List.mem_toFinset.mpr (((one_list ha hδ).mp hv).1)
  have heq {w z : RawTriple} (hw : globalBest δ w) (hz : globalBest δ z)
      (hx : supportSize w < supportSize z) : crossing z w = δ :=
    le_antisymm ((score_ge_cross hw.1 hz.1 hx δ).mp (hw.2 z hz.1))
      ((score_le_cross hw.1 hz.1 hx δ).mp (hz.2 w hw.1))
  rcases hd.lt_or_gt with h|h
  · exact ⟨(u,t),Finset.mem_product.mpr ⟨inside hu,inside ht⟩,heq ht hu h⟩
  · exact ⟨(t,u),Finset.mem_product.mpr ⟨inside ht,inside hu⟩,heq hu ht h⟩

#print axioms locally_finite_switches
#print axioms next_switch
#print axioms switches_near_one
#print axioms infinitely_many_switches

end ABCHeight.Direct
