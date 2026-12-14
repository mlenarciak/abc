import WittEndScale
import WittEndAxis

/-!
# Second coefficient extraction by the ordinary coordinates above zero
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial WittVector Filter

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {I : Finset ℕ}
    {f : ℕ → MP k} {m N i : ℕ} {d : Exp}

def endSize (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (f : ℕ → MP k) (N : ℕ) : Prop :=
  ∀ u ∈ endTerms I f, ∀ j ∈ u.2.support, (wittAdd p j).totalDegree < N

theorem endSize_eventually (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (f : ℕ → MP k) :
    ∀ᶠ N in atTop, endSize p I f N := by
  unfold endSize
  exact (eventually_all_finset _).mpr fun _ _ =>
    (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _

def endFace (p N : ℕ) (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) :=
  (endMax p I f i d).filter fun u => tailWt N u.2 = tailWt N d

omit [Fact p.Prime] in
theorem endFace_mem {u : EndTerm} :
    u ∈ endFace p N I f i d ↔
      (Active I f u.1 u.2 ∧ Index p u.1 u.2 = Index p i d) ∧ tailWt N u.2 = tailWt N d := by
  simp only [endFace,endMax,Finset.mem_filter,mem_endTerms]

theorem tailPower_sum (N : ℕ) (d : Exp) :
    (d.sum fun j l => tailPower N j * l) = tailWt N d := by
  simp only [tailWt,Finsupp.sum,tailPower,ite_mul,zero_mul]

omit [Fact p.Prime] in
theorem endLead_prod (x : k) (d : Exp) :
    (∏ j ∈ d.support, endLead p x j ^ d j) = (1+x^p)^(d 0) := by
  rw [Finset.prod_eq_single 0]
  · simp [endLead]
  · intro j _ hj
    simp [endLead,hj]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

theorem Leading.axis_value [Infinite k] [CharP k p] (hl : Leading p N I f i d)
    (hm : Opposite p I f m) (hN : endSize p I f N) :
    Small m (fun x => ∑ u ∈ endFace p N I f i d,
      x^u.1 * (f u.1).coeff u.2 * (1+x^p)^(u.2 0)) := by
  let s := endMax p I f i d
  let c (u : EndTerm) (x : k) := x^u.1 * (f u.1).coeff u.2
  have hU (u : EndTerm) (hu : u ∈ s) (j : ℕ) (hj : j ∈ u.2.support) (x : k) :
      TopAt (endShift p N x j) (tailPower N j) (endLead p x j) :=
    endShift_top (hN u (Finset.mem_filter.mp hu).1 j hj) x
  have hD (u : EndTerm) (hu : u ∈ s) :
      (u.2.sum fun j l => tailPower N j * l) ≤ tailWt N d := by
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    rw [tailPower_sum]
    exact ((hl.2 _ _ (mem_endTerms.mp hu)).2 he).1
  have heval (t : k) : Small m (fun x =>
      ∑ u ∈ s, c u x * ∏ j ∈ u.2.support, (endShift p N x j).eval t ^ u.2 j) := by
    simp only [endShift_eval]
    exact hl.max_value hm (WittVector.map (evalRingHom t) (endAxis p N k))
  have hs := small_leading_monomials s (fun u => u.2) c (tailPower N)
    (endShift p N) (endLead p) hU hD heval
  simpa only [s,c,tailPower_sum,endFace,endLead_prod] using hs

end ABCHeight.WittArc
